#!/usr/bin/env python3
"""Build the paper twice, then rebuild in isolation from the source zip."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
src = root/'paper'
slug = 'sqg-supercritical-dissipation'
out = root/'output'/'pdf'
dist = root/'dist'
work = root/'tmp'/'pdfs'

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def check_sources():
    main = (src/'main.tex').read_text()
    names = re.findall(r'\\input\{([a-zA-Z0-9_-]+)\}',main)
    require(len(names) == len(set(names)) and names[0] == 'introduction' and
            names[-1] == 'references', 'Check introduction and references in main.tex')
    files = [src/'main.tex'] + [src/(name+'.tex') for name in names]
    text = '\n'.join(f.read_text() for f in files)
    cite = {k.strip() for g in re.findall(r'\\cite(?:\[[^\]]+\])?\{([^}]*)\}',text)
            for k in g.split(',')}
    bib = re.findall(r'\\bibitem\{([^}]+)\}',text)
    require(cite and set(bib)==cite and len(set(bib))==len(bib),
            'Missing, unused or duplicate references '+str(cite.symmetric_difference(bib)))
    labels = re.findall(r'\\label\{([^}]+)\}',text)
    refs = set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',text))
    require(refs.issubset(labels) and len(set(labels))==len(labels),
            'Unresolved or duplicate labels '+str(refs.difference(labels)))
    require(not re.search(r'\b(?:FIXME|TODO|TBD)\b',text),'Unfinished copy')
    print(f'{len(files)} TeX files, {len(bib)} cited entries, {len(labels)} unique labels')
    return files

def make_archive(files, path):
    with ZipFile(path,'w') as z:
        for p in files:
            item = ZipInfo(p.name,(2026,12,26,0,0,0))
            item.external_attr = 0o100644 << 16
            z.writestr(item,p.read_bytes(),compress_type=ZIP_DEFLATED)

def build(where):
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH='1798243200',FORCE_SOURCE_DATE='1',TZ='UTC')
    for i in range(3):
        cp = subprocess.run(['pdflatex','-no-shell-escape','-file-line-error',
             '-halt-on-error','-interaction=nonstopmode','main.tex'],cwd=where,
             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
        require(cp.returncode==0,cp.stdout.decode(errors='replace')[-2200:])
    log = (where/'main.log').read_text(errors='replace')
    bad = [line for line in log.splitlines() if re.search(
            r'undefined|Overfull|multiply defined|LaTeX Warning|rerun to|get cross-references right|Missing character',
            line,re.IGNORECASE)]
    require(not bad,'\n'.join(bad))
    return (where/'main.pdf').read_bytes()

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='check source links only')
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--growth',action='store_true',help='build the independent norm inflation paper')
    group.add_argument('--partial',action='store_true',help='build the independent dimension paper')
    args=parser.parse_args()
    if args.partial:
        src = root/'partial'
        slug = 'sqg-moving-cylinders'
    if args.growth:
        src = root/'growth'
        slug = 'sqg-norm-inflation'
    files=check_sources()
    if not args.check:
        for folder in [work,out,dist]:
            folder.mkdir(exist_ok=True,parents=True)
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            base=Path(tmp)
            clean=base/'clean'
            clean.mkdir()
            for f in files:
                shutil.copyfile(f,base/f.name)
            path=base/(slug+'-tex.zip')
            make_archive(files,path)
            pdf=build(base)
            with ZipFile(path) as z:
                require(z.testzip() is None,'Invalid source zip')
                z.extractall(clean)
            check_pdf=build(clean)
            require(pdf==check_pdf,'Standalone build differs from original')
            (out/(slug+'.pdf')).write_bytes(pdf)
            shutil.copyfile(path,dist/path.name)
            print(f'Standalone source zip verified. {len(pdf)} PDF bytes identical.')
