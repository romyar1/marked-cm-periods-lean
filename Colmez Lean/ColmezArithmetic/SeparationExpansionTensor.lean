import ColmezArithmetic.SeparationExpansionSquare

/-!
# The analytic factor of an arbitrary algebraic power comparison

Rigidification determines the scalar of the theta-frame comparison.
We keep the transition function of the number-field isomorphism in
the formula, even when it varies on the chart.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

variable {E : Type} [Field E] [CMType E]

private lemma tower_norm (N : ℕ) (z : TorusSpace E) :
    pullForm (multiplication E N) (fockForm _) z z =
      (N^2 • pullForm (multiplication E 1) (fockForm _)) z z := by
  rw [smul_apply,smul_apply]
  change fockForm _ ((2 * N) • z) ((2 * N) • z) =
    N^2 • fockForm _ ((2 * 1 : ℕ) • z) ((2 * 1 : ℕ) • z)
  rw [show 2 * N = N * (2 * 1) by omega,mul_smul,map_nsmul,
    map_nsmul (fockForm _),smul_apply,← mul_smul,pow_two]

namespace PowerBase.FibreMap.LocalFrame
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y} {j : D.I} {k : D'.I}
    (V : b.LocalFrame j) (W : b'.LocalFrame k)

set_option maxHeartbeats 1200000 in
theorem factor_tensor {m : D'.A.left ⟶ D.A.left}
    {f : D'.I × (Fin (N^2) → D.I) → PointFn D'.A.left}
    (h : b.IdentitySquare b' m) (hf : (Comparison D D' m).IsFrame f) (hl : Y.u.lattice ≤ X.u.lattice)
    (hv : V.factor 0 = 1) (hw : W.factor 0 = 1) :
    (fun z => W.factor z * f (k,fun _ => j) (of ℂ) (b'.point z)) =ᶠ[𝓝 0]
      fun z => f (k,fun _ => j) (of ℂ) (b'.point 0) * V.factor z ^ (N^2) := by
  obtain ⟨g,w,he,hcomp,hframe⟩ := V.tensor_frame W h hf
  have hmap (z) : atGeneric X.u.expMap (ContinuousLinearMap.id ℂ _ z) =
      atGeneric Y.u.expMap z ≫ g := he z
  have hlat : ∀ z ∈ Y.u.lattice, ContinuousLinearMap.id ℂ _ z ∈ X.u.lattice :=
    fun _ hz => hl hz
  obtain ⟨_,_,c,hc⟩ := Y.coords.riemannForm_eq_of_isFrame
    ((X.coords.pull _ hmap hlat).pow (N^2)) hcomp Y.u.holomorphicAt Y.u.atGeneric_add_of_mem
  have step (z : TorusSpace E) (hy : Y.θ z W.i ≠ 0) (hx : X.θ z V.i ≠ 0)
      (hk : LandsIn (b'.point z) (D'.L.opens k)) (hj : LandsIn (b.point z) (D.L.opens j)) :
      W.factor z * f (k,fun _ => j) (of ℂ) (b'.point z) = c * V.factor z ^ (N^2) := by
    have hp := hframe (of ℂ) (atGeneric Y.u.expMap z)
      (((Y.coords.hasFieldCoords z) W.i).1.mpr (isUnit_iff_ne_zero.mpr hy)) hk
      (by rw [← he]; exact ((X.coords.hasFieldCoords z) V.i).1.mpr (isUnit_iff_ne_zero.mpr hx))
      (by rw [← he]; exact hj)
    have hu := hc W.i (fun _ => V.i) z hy (by
      change ∏ _ : Fin (N^2), X.θ z V.i ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => hx)
    change w (W.i,fun _ => V.i) (of ℂ) (atGeneric Y.u.expMap z) = c * Complex.exp ((pullForm (multiplication E N) (fockForm _) z z -
      (N^2 • pullForm (multiplication E 1) (fockForm _)) z z) / 2) *
        (∏ _ : Fin (N^2), X.θ z V.i) / Y.θ z W.i at hu
    rw [tower_norm,sub_self,zero_div,Complex.exp_zero,mul_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at hu
    rw [factor, mul_assoc,show f (k,fun _ => j) (of ℂ) (b'.point z) =
      f (k,fun _ => j) (of ℂ) (atGeneric Y.u.expMap z ≫ b'.π.left) from rfl,
      hp,hu,← he,factor,mul_pow]
    field_simp
  have h0 := step 0 W.nonzero V.nonzero W.inside V.inside
  rw [hv,hw,one_pow,mul_one,one_mul] at h0
  have hX : ContinuousAt (fun z => X.θ z V.i) 0 :=
    (X.coords.mem_thetaSpace V.i).1.continuous.continuousAt
  have hY : ContinuousAt (fun z => Y.θ z W.i) 0 :=
    (Y.coords.mem_thetaSpace W.i).1.continuous.continuousAt
  filter_upwards [hY.eventually_ne W.nonzero,hX.eventually_ne V.nonzero,
    (b'.holomorphic (PointFn.isRegularOn_ofSection 0) W.inside).1,
    (b.holomorphic (PointFn.isRegularOn_ofSection 0) V.inside).1] with z hy hx hk hj
  exact (step z hy hx hk hj).trans (congrArg (· * V.factor z ^ (N^2)) h0.symm)

end PowerBase.FibreMap.LocalFrame
end Colmez.Vacuum
