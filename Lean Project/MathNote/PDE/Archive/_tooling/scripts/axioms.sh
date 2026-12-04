#!/bin/bash
# 关键定理的公理依赖检查（应只出现 propext / Classical.choice / Quot.sound）。
set -u
export PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
cd "/home/sk2063/Math Project/Lean Project" || exit 1
T=$(mktemp /tmp/axcheck.XXXXXX.lean)
cat > "$T" <<'INNER'
import MathNote.PDE.Chapter5
#print axioms LeanProject.PDE.bnd_domain_divergence
#print axioms LeanProject.PDE.traceOperatorCore_kernel
#print axioms LeanProject.PDE.memW1p_of_diffQuot_bounded
#print axioms LeanProject.PDE.memWkp0On_iff_zeroTrace
#print axioms LeanProject.PDE.hardyInequality
#print axioms LeanProject.PDE.rellichKondrachov
#print axioms LeanProject.PDE.extension_exists
INNER
timeout 1500 lake env lean "$T" 2>&1
rm -f "$T"
