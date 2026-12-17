import ColmezArithmetic.SeparationExpansionTensor

/-!
# The corrected local coordinate of a section

The algebraic power isomorphism contributes its value at zero
divided by its value at the variable point. The same regular
function serves both complex fibres.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat Filter
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {m : D'.A.left ⟶ D.A.left} (j : D.I) (k : D'.I)
    (f : D'.I × (Fin (N^2) → D.I) → PointFn D'.A.left)

def valueZero : D'.k := f (k,fun _ => j) (of D'.k) (0 : D'.Points).left

def corrected (q : D'.Sections) : PointFn D'.A.left :=
  (valueZero j k f • q).val k * fun R t => Ring.inverse (f (k,fun _ => j) R t)

lemma corrected_regular (hf : (Comparison D D' m).IsFrame f) (q : D'.Sections) :
    (corrected j k f q).IsRegularOn ((Comparison D D' m).opens (k,fun _ => j)) :=
  (((valueZero j k f • q).property.1.1 k).mul (hf.inv.1.1 (k,fun _ => j))).mono
    (le_inf inf_le_left le_rfl)

namespace FibreMap
variable {E : Type} [Field E] [CMType E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y}

lemma value_origin {U : D'.A.left.Opens} {a : PointFn D'.A.left}
    (ha : a.IsRegularOn U) (h : LandsIn (b'.point 0) U) :
    a (of ℂ) (b'.point 0) = b'.embedding (a (of D'.k) (0 : D'.Points).left) := by
  rw [point_zero] at h ⊢
  apply ha (ofHom b'.embedding)
  rw [landsIn_iff_mem] at h ⊢
  change (0 : D'.Points).left (specMap b'.embedding (IsLocalRing.closedPoint ℂ)) ∈ U at h
  rwa [Subsingleton.elim (specMap b'.embedding (IsLocalRing.closedPoint ℂ))
    (IsLocalRing.closedPoint D'.k)] at h

variable {j k f}

set_option maxHeartbeats 950000 in
theorem LocalFrame.corrected_read (V : b.LocalFrame j) (W : b'.LocalFrame k)
    (h : b.IdentitySquare b' m) (hf : (Comparison D D' m).IsFrame f)
    (hl : Y.u.lattice ≤ X.u.lattice) (hv : V.factor 0 = 1) (hw : W.factor 0 = 1)
    (q : D'.Sections) :
    Y.read q =ᶠ[𝓝 0] fun z => corrected j k f q (of ℂ) (b'.point z) * V.factor z ^ (N^2) := by
  have hc := V.comparison_inside W h
  have h0 : f (k,fun _ => j) (of ℂ) (b'.point 0) = b'.embedding (valueZero j k f) :=
    value_origin (hf.1.1 _) hc
  filter_upwards [W.factor_read q,V.factor_tensor W h hf hl hv hw,
    (b'.holomorphic (hf.1.1 _) hc).1] with z hz hpow hin
  have hu := hf.2 _ (of ℂ) (b'.point z) hin
  have hs : (valueZero j k f • q).val k (of ℂ) (b'.point z) =
      b'.embedding (valueZero j k f) * q.val k (of ℂ) (b'.point z) := by
    change (Spec.preimage (b'.point z ≫ D'.A.hom)).hom (valueZero j k f) * _ = _
    rw [point_base,Spec.preimage_map]
    rfl
  rw [h0] at hpow
  rw [hz,corrected,Pi.mul_apply,Pi.mul_apply,hs]
  calc
    _ = q.val k (of ℂ) (b'.point z) * (W.factor z * f (k,fun _ => j) (of ℂ) (b'.point z)) *
        Ring.inverse (f (k,fun _ => j) (of ℂ) (b'.point z)) := by
          rw [mul_assoc,mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]
    _ = _ := by rw [hpow]; ring

end FibreMap
end PowerBase
end Colmez.Vacuum
