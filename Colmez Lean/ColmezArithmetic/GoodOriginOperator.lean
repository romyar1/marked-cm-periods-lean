import ColmezArithmetic.GoodTangentScalar
import ColmezArithmetic.GoodSchemeJet
import ColmezArithmetic.GoodPointOperator

/-!
# Differential of a scalar endomorphism in the integral chart
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
  Local.Good Local.SeriesPoint Tate.FormalInverse
open scoped Classical Matrix
attribute [local instance] periodPrime

variable {O L : Type} [Ring O] [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    {p : Nat.Primes} {φ : L →+* PadicAlgCl p.val} (D : C.OriginChart p φ)
    [ModuleObj O C.A] {m : O → Matrix (Fin n) (Fin n) (of L)}

theorem OriginChart.scalar_lattice
    (ha : IsLieChart C.A (genericBase L) C.V C.z m) (a : O)
    {d : Fin n → L} (hd : m a = Matrix.diagonal d) (v w : C.lattice)
    (he : w.val = d * v.val) :
    (jac (D.affine.scalar a)).map (valRingCp p.val).subtype *ᵥ C.originValue p φ D v =
      C.originValue p φ D w := by
  apply D.affine.scalar_jac_of_point
  rw [D.jet_lattice,D.jet_lattice,← ModuleObj.comp_smul,he]
  exact congrArg (fun y => dualBaseChange (completed p φ) (genDualBase_eq L) (jetBase p φ) ≫ y)
    (C.tangent_scalar ha a hd v.val)

end Colmez.HodgeChart
