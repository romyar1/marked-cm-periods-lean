import ColmezArithmetic.SeparationExpansionFrame

/-!
# The common frame for all the even powers

On the valuative models we compare the pullback of the fourth
power, raised to the power `N²`, with the line of level `N`.
The comparison concerns line isomorphisms on the overlap of the
charts. The Riemann form calculation and rigidification leave
no scalar in the corresponding analytic frame identity.
-/

noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

variable {E : Type} [Field E] [CMType E]

private lemma tensor_norm (N : ℕ) (z : TorusSpace E) :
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

/-- Compatibility of algebraic line identifications on the chart
of the origin. Here the level-`N` trivialization is chosen to be
the tensor power of the level-one trivialization. -/
def IsPower : Prop :=
  ∃ (g : Y.A.left ⟶ X.A.left) (w : Y.I × (Fin (N^2) → X.I) → PointFn Y.A.left),
    (∀ z, atGeneric X.u.expMap z = atGeneric Y.u.expMap z ≫ g) ∧
    (Y.L.mul ((X.L.pull g).pow (N^2)).inv).IsFrame w ∧
    ∀ (B : CommRingCat) (p : Spec B ⟶ Y.A.left),
      LandsIn p (Y.L.opens W.i) → LandsIn (p ≫ b'.π.left) (D'.L.opens k) →
      LandsIn (p ≫ g) (X.L.opens V.i) → LandsIn ((p ≫ g) ≫ b.π.left) (D.L.opens j) →
        W.u (W.i,k) B p =
          w (W.i,fun _ => V.i) B p * V.u (V.i,j) B (p ≫ g) ^ (N^2)

set_option maxHeartbeats 1200000 in
theorem factor_power (h : V.IsPower W) (hl : Y.u.lattice ≤ X.u.lattice)
    (hv : V.factor 0 = 1) (hw : W.factor 0 = 1) :
    W.factor =ᶠ[𝓝 0] fun z => V.factor z ^ (N^2) := by
  obtain ⟨g,w,he,hcomp,hframe⟩ := h
  have hmap (z) : atGeneric X.u.expMap (ContinuousLinearMap.id ℂ _ z) =
      atGeneric Y.u.expMap z ≫ g := he z
  have hlat : ∀ z ∈ Y.u.lattice, ContinuousLinearMap.id ℂ _ z ∈ X.u.lattice :=
    fun _ hz => hl hz
  obtain ⟨_,_,c,hc⟩ := Y.coords.riemannForm_eq_of_isFrame
    ((X.coords.pull _ hmap hlat).pow (N^2)) hcomp Y.u.holomorphicAt Y.u.atGeneric_add_of_mem
  have step (z : TorusSpace E) (hy : Y.θ z W.i ≠ 0) (hx : X.θ z V.i ≠ 0)
      (hk : LandsIn (b'.point z) (D'.L.opens k)) (hj : LandsIn (b.point z) (D.L.opens j)) :
      W.factor z = c * V.factor z ^ (N^2) := by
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
    rw [tensor_norm,sub_self,zero_div,Complex.exp_zero,mul_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin] at hu
    rw [factor,factor,hp,hu,← he,mul_pow]
    field_simp
  have h0 := step 0 W.nonzero V.nonzero W.inside V.inside
  rw [hv,hw,one_pow,mul_one] at h0
  have hf (z : TorusSpace E) (hy : Y.θ z W.i ≠ 0) (hx : X.θ z V.i ≠ 0)
      (hk : LandsIn (b'.point z) (D'.L.opens k)) (hj : LandsIn (b.point z) (D.L.opens j)) :
      W.factor z = V.factor z ^ (N^2) := by rw [step z hy hx hk hj,← h0,one_mul]
  have hX : ContinuousAt (fun z => X.θ z V.i) 0 :=
    (X.coords.mem_thetaSpace V.i).1.continuous.continuousAt
  have hY : ContinuousAt (fun z => Y.θ z W.i) 0 :=
    (Y.coords.mem_thetaSpace W.i).1.continuous.continuousAt
  filter_upwards [hY.eventually_ne W.nonzero,hX.eventually_ne V.nonzero,
    (b'.holomorphic (PointFn.isRegularOn_ofSection 0) W.inside).1,
    (b.holomorphic (PointFn.isRegularOn_ofSection 0) V.inside).1] with z hy hx hk hj
  exact hf z hy hx hk hj

end PowerBase.FibreMap.LocalFrame
end Colmez.Vacuum
