import Jackson

-- Print the public statements, the conventions behind the finite-set version,
-- and the transitive axiom footprint of the complete proofs.
#check Jackson.jackson_large
#print Jackson.JacksonLarge
#print Jackson.Host
#print Jackson.Strong
#print Jackson.Path
#print Jackson.Cycle
#print Jackson.LongCycle
#check Jackson.jackson_finite
#print axioms Jackson.jackson_large
#print axioms Jackson.jackson_finite
