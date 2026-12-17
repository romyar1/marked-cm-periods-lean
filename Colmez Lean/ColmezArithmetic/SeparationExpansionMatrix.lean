import ColmezArithmetic.SeparationExpansionGradient

/-!
# A finite test in an étale chart

Choose an affine neighbourhood inside the given étale chart.
For a regular function the algebraic gradient at the origin
computes its first derivative in both fibres.

The restriction lemma adapts Axiom Math, revision c578e9b1,
Apache 2.0, `Lib/GroupScheme/Raynaud/FormalKernelCoordinates.lean`,
lines 18–31.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat PointFn
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

private theorem restrict_chart {ι : Type} {X S : Scheme} {f : X ⟶ S} {U V : X.Opens} {z : ι → Γ(X,V)}
    (h : IsEtaleChart f V z) (i : U ≤ V) :
    IsEtaleChart f U (fun k ↦ X.presheaf.map (homOfLE i).op (z k)) := by
  intro C D ψ sq t x l hx base coord
  have read {B : CommRingCat} {v : Spec B ⟶ X} (hv : LandsIn v U) (k : ι) :=
    ofSection_map (z k) (homOfLE i).op hv
  have hc : ψ ∘ l = (fun s ↦ ofSection s D x) ∘ z :=
    funext fun k ↦ (congrFun coord k).trans (read hx k)
  obtain ⟨y,⟨red,values⟩,unique⟩ := h x l (hx.mono i) base hc
  have hy : LandsIn y.left U := sq.landsIn_of_comp (red ▸ hx)
  refine ⟨y,⟨red,funext fun k ↦ (read hy k).trans (congrFun values k)⟩,?_⟩
  intro v hv
  have hU : LandsIn v.left U := sq.landsIn_of_comp (hv.1 ▸ hx)
  exact unique v ⟨hv.1,funext fun k ↦ (read hU k).symm.trans (congrFun hv.2 k)⟩

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E E' : Type} [Field E] [Field E'] [CMType E] [CMType E']
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E' N D.Sections D.J}
    (b : D.FibreMap X) (b' : D.FibreMap Y)
    {I : Type} [Fintype I] (e : InfinitePlace E ≃ I) (e' : InfinitePlace E' ≃ I)
    (r r' : I → ℂ) {V U : D.A.left.Opens} {J : Type} [Fintype J]
    {y : J → Γ(D.A.left,V)}

omit [Fintype I] in
lemma inside_of_zero (h : LandsIn (0 : D.Points).left U) : LandsIn (b.point 0) U := by
  rw [point_zero]
  exact h.comp _

private theorem first_restrict (h : LandsIn (0 : D.Points).left U) (i : U ≤ V)
    (a : Γ(D.A.left,V)) (v : I → ℂ) :
    b.first e r (ofSection (D.A.left.presheaf.map (homOfLE i).op a)) v =
      b.first e r (ofSection a) v := by
  have h₀ : LandsIn (b.ray e r v 0) U := by rw [ray_zero]; exact b.inside_of_zero h
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [((b.ray_holomorphic e r v) (isRegularOn_ofSection 0) h₀).1] with z hz
  exact ofSection_map a (homOfLE i).op hz

private theorem first_gradient (ha : IsAffineOpen V) (hy : IsEtaleChart D.A.hom V y)
    (h : LandsIn (0 : D.Points).left V) (a : Γ(D.A.left,V)) (v : I → ℂ) :
    b.first e r (ofSection a) v =
    ∑ j, b.embedding (ofSection (hy.gradient ha j a) (of D.k) (0 : D.Points).left) *
      b.first e r (ofSection (y j)) v := by
  have h₀ : LandsIn (b.ray e r v 0) V := by rw [ray_zero]; exact b.inside_of_zero h
  refine (derivative_gradient ha hy (b.ray_holomorphic e r v)
    (fun z => b.point_base _) h₀ a).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [ray_zero,point_zero]
  exact congrArg (· * b.first e r (ofSection (y j)) v)
    (isRegularOn_ofSection (hy.gradient ha j a) (ofHom b.embedding) _ h)

set_option maxHeartbeats 900000 in
theorem common_of_matrix (hy : IsEtaleChart D.A.hom V y)
    (h : LandsIn (0 : D.Points).left V) (M : Matrix J I D.k)
    (hp : ∀ j i, b.first e r (ofSection (y j)) (Pi.single i 1) = b.embedding (M j i))
    (hp' : ∀ j i, b'.first e' r' (ofSection (y j)) (Pi.single i 1) = b'.embedding (M j i)) :
    b.CommonTangent b' e e' r r' := by
  obtain ⟨U,ha,hm,inc⟩ := exists_isAffineOpen_mem_and_subset (U := V)
    (x := (0 : D.Points).left (IsLocalRing.closedPoint D.k)) (landsIn_iff_mem.mp h)
  have hu : LandsIn (0 : D.Points).left U := landsIn_iff_mem.mpr hm
  have hz := restrict_chart hy inc
  refine ⟨U,ha,b.inside_of_zero hu,b'.inside_of_zero hu,fun a i =>
    ⟨∑ j, ofSection (hz.gradient ha j a) (of D.k) (0 : D.Points).left * M j i,?_,?_⟩⟩
  · rw [b.first_gradient e r ha hz hu,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [first_restrict _ _ _ hu inc,hp,map_mul]
  · rw [b'.first_gradient e' r' ha hz hu,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [first_restrict _ _ _ hu inc,hp',map_mul]

end PowerBase.FibreMap
end Colmez.Vacuum
