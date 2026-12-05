import Moldavanskii1163

/-! Negative control.  The formalization is CONDITIONAL on the cited theorems: `answer` and
`answer'` take them as explicit hypotheses.  The unconditional statement must NOT be accepted.
This file is expected to FAIL to compile (type mismatch: `answer'` is a function of four
hypotheses, not a proof of `OriginalQuestion`). -/

example : Moldavanskii1163.OriginalQuestion.{0} := Moldavanskii1163.answer'
