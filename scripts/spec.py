#!/usr/bin/env python3
"""Keep the mathlib-only challenge independent of every local proof module."""
from pathlib import Path
import sys
root = Path(__file__).resolve().parents[1]
base = (root / 'Spec.lean').read_text()
body = base.removesuffix('end PeriodicSQG\n')
assert body != base
challenge = body + '''/-! These placeholders are isolated Comparator inputs. -/
theorem alternative : Alternative := by sorry
theorem stability : Stability := by sorry
theorem largeData : LargeData := by sorry
theorem allPowers : AllPowers := by sorry
theorem shells : Shells := by sorry
theorem logarithmic : Logarithmic := by sorry
theorem adaptive : AdaptiveObstruction := by sorry
theorem oscillatory : Oscillatory := by sorry
theorem fastTransfer : FastTransfer := by sorry
theorem oddComparison : OddComparison := by sorry
theorem directedTransfer : DirectedTransfer := by sorry
theorem transientTransfer : TransientTransfer := by sorry
theorem shearStability : ShearStability := by sorry
theorem shearWaves : ShearWaves := by sorry
theorem shearRise : ShearRise := by sorry

end PeriodicSQG
'''
target = root / 'Challenge.lean'
if sys.argv[1:] == ['--write']:
    target.write_text(challenge)
elif sys.argv[1:] or challenge != target.read_text():
    raise SystemExit("Check Spec.lean and Challenge.lean for statement drift")
