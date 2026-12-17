import ColmezArithmetic.SeparationExpansionScalar
import ColmezArithmetic.SeparationExpansionLift

/-!
# The common algebraic normalization of the multiplication pullback

Compute the scalar of the line isomorphism on any section nonzero at
zero. Both values in the quotient are taken over the upper field and
are independent of which of the two complex embeddings is used.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y}
    {j : D.I} {k : D'.I} (V : b.LocalFrame j) (W : b'.LocalFrame k)
    {f : D'.A.left ⟶ D.A.left} {T : D.Sections → D'.Sections} {a : 𝓞 E}

def adjustment (f : D'.A.left ⟶ D.A.left) (T : D.Sections → D'.Sections)
    (j : D.I) (k : D'.I) (q : D.Sections) : D'.k :=
  q.val j (of D'.k) ((0 : D'.Points).left ≫ f) / (T q).val k (of D'.k) (0 : D'.Points).left

namespace FibreMap

omit [WeilData E] in
theorem Realizes.point_zero (h : b.Realizes b' f a) : b.point 0 = b'.point 0 ≫ f := by
  obtain ⟨g,hg,he⟩ := h
  have h0 := he 0
  rw [map_zero] at h0
  rw [point,point,h0,Category.assoc,hg,Category.assoc]

omit [WeilData E] in
theorem LocalFrame.source_zero (h : b.Realizes b' f a) (hv : V.factor 0 = 1) (q : D.Sections) :
    X.read q 0 = b'.embedding (q.val j (of D'.k) ((0 : D'.Points).left ≫ f)) := by
  rw [(V.factor_read q).eq_of_nhds,hv,mul_one,h.point_zero]
  exact value_origin ((q.property.1.1 j).pull f) (landsIn_preimage.mpr
    (by rw [← h.point_zero]; exact V.inside))

set_option maxHeartbeats 1050000 in
theorem LocalFrame.normalized_lift (h : b.Realizes b' f a) (hT : IsSectionLift D'.L D.L f T)
    (ha : (a : E) * star (a : E) = ((N ^ 2 : ℕ) : E))
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    (hv : V.factor 0 = 1) (hw : W.factor 0 = 1)
    (q₀ : D.Sections) (hn : X.read q₀ 0 ≠ 0) (q : D.Sections) :
    Y.read (adjustment f T j k q₀ • T q) = X.read q ∘ diagonal a := by
  obtain ⟨c,hc⟩ := h.read_lift hT ha hX hY
  have hz := congrFun (hc q₀) 0
  simp only [Function.comp_apply,map_zero,Pi.smul_apply,smul_eq_mul] at hz
  have hy : Y.read (T q₀) 0 ≠ 0 := fun he => hn (by rw [hz,he,mul_zero])
  have hadj : b'.embedding (adjustment f T j k q₀) = c := by
    rw [adjustment,map_div₀,← V.source_zero h hv,← W.read_zero hw,div_eq_iff hy]
    exact hz
  rw [b'.read_smul,hadj,hc]

end FibreMap
end PowerBase
end Colmez.Vacuum
