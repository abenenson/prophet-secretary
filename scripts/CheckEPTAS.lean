import ProphetSeparation.EPTAS.Compiler

/-!
# Executable checks for the approximation scheme

Run `lake env lean scripts/CheckEPTAS.lean` to test the zero and positive cases.

Deterministic one (listed twice) and an independent fair draw of zero
or four. The optimum is 9/4 and the expected maximum is 5/2. At accuracy
1/2 the table uses both flags. Its bracket is [83/40, 181/80].
-/
open ProphetSeparation.EPTAS

private def trial : ListedInput :=
  ⟨⟨1,2⟩, [[⟨⟨1,1⟩,⟨1,2⟩⟩, ⟨⟨1,1⟩,⟨1,2⟩⟩],
    [⟨⟨0,1⟩,⟨1,2⟩⟩, ⟨⟨4,1⟩,⟨1,2⟩⟩]]⟩

private def zeroTrial : ListedInput := ⟨⟨1,2⟩, [[⟨⟨0,1⟩,⟨1,1⟩⟩]]⟩

-- The executable tests exercise both branches on inputs in the theorem's domain.
example : trial.Valid := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide
  · intro i
    change Fin 2 at i
    fin_cases i <;> change (1:ℝ)/2 + (1/2 + 0) = 1 <;> norm_num

example : zeroTrial.Valid := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · decide
  · intro i
    change Fin 1 at i
    fin_cases i
    change (1:ℝ)/1 + 0 = 1
    norm_num

#eval show IO Unit from do
  let z := (compile zeroTrial).out
  unless z.reject && z.flags.isEmpty && z.table.isEmpty &&
      z.lo.num == 0 && z.lo.den == 1 && z.hi.num == 0 && z.hi.den == 1 do
    throw <| IO.userError "unexpected zero-scale output"
  IO.println "Verified the zero-scale output."

#eval show IO Unit from do
  let r := compile trial
  let o := r.out
  unless !o.reject && o.flags == [0,1] && o.b == 0 && o.table.length == 12 &&
      o.lo.den > 0 && 40*o.lo.num == 83*o.lo.den &&
      o.hi.den > 0 && 80*o.hi.num == 181*o.hi.den do
    throw <| IO.userError "unexpected two-label bracket"
  IO.println "Verified the two-label bracket [83/40, 181/80] and flags."
