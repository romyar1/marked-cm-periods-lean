import ColmezArithmetic.GoodOriginOperator

/-!
# An integral map of the formal law for a diagonal action on the Lie lattice
-/

noncomputable section
namespace Colmez.HodgeChart
open New New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
  Local.Good Local.SeriesPoint Tate.FormalInverse MvPowerSeries
open scoped Classical Matrix
attribute [local instance] periodPrime

variable {O L : Type} [Ring O] [Field L] [NumberField L] {n : ℕ} {C : HodgeChart L n}
    {p : Nat.Primes} {φ : L →+* PadicAlgCl p.val} (D : C.OriginChart p φ)
    [ModuleObj O C.A] {m : O → Matrix (Fin n) (Fin n) (of L)}

theorem OriginChart.exists_lattice_map
    (ha : IsLieChart C.A (genericBase L) C.V C.z m) (a : O)
    {d : Fin n → L} (hd : m a = Matrix.diagonal d)
    (g : C.lattice → C.lattice) (he : ∀ v, (g v).val = d * v.val) :
    ∃ F : Fin n → MvPowerSeries (Fin n) (valRingCp p.val),
      (∀ t, (F t).constantCoeff = 0) ∧
      (∀ t, (D.affine.integralLaw.D t).subst F = (F t).subst D.affine.integralLaw.D) ∧
      ∀ v : C.lattice, (jac F).map (valRingCp p.val).subtype *ᵥ C.originValue p φ D v =
        C.originValue p φ D (g v) :=
  ⟨D.affine.scalar a,D.affine.scalar_zero a,D.affine.scalar_commutes a,
    fun v => D.scalar_lattice ha a hd v (g v) (he v)⟩

end Colmez.HodgeChart
