import CicCubical.CicL
import CicCubical.CcttL
import CicCubical.TransL

/-!
# Axiom Audit Gate (`AxiomCheck`)

Prints the exact axiom footprint of every headline theorem in `CicCubical`.
All Stratum L theorems are expected to depend on **zero axioms**.
-/

#print axioms CicCubical.CcttL.el_proof_irrel
#print axioms CicCubical.TransL.fwdL_sound
#print axioms CicCubical.TransL.fwdL_conv_sound
#print axioms CicCubical.TransL.bwdL_sound
#print axioms CicCubical.TransL.bwdL_conv_sound
#print axioms CicCubical.TransL.conservativityL_cic
#print axioms CicCubical.TransL.conservativityL_cctt
#print axioms CicCubical.TransL.conservativityL
