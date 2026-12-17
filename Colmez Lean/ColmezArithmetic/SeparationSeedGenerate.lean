import ColmezArithmetic.SeparationSeedBase
import Lib.General.Geometry.GeometricPoints

/-!
# Linear systems from pointwise generation

On a proper complex variety choose one nonvanishing section at
each point of the uniformising space. The nonvanishing opens
already cover the scheme. Compactness supplies a finite family.
This specializes the open-cover argument of Axiom Math c578e9b1,
Apache 2.0, `New/Derivatives/Sharpness/TamePrincipalOffLevel.lean`.
-/
noncomputable section
open New New.Variety New.PointFn New.LineBundle CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
variable {A : Over (Spec (of ℂ))} [IsAbelianScheme A] {I : Type} (L : LineBundle A.left I)
    {V : Type} [FinComplexSpace V] (U : Uniformisation A V)

def GeneratedPic (A : Over (Spec (of ℂ))) (c : Pic A.left) : Prop :=
  ∃ (J : Type) (N : LineBundle A.left J), N.IsLinearSystem ∧ N.picClass = c

omit [IsAbelianScheme A] in
theorem GeneratedPic.twice {c : Pic A.left} (h : GeneratedPic A c) :
    GeneratedPic A (2 • c) := by
  obtain ⟨I,N,hn,rfl⟩ := h
  exact ⟨I × I,N.mul N,hn.mul hn,(two_smul ℕ N.picClass).symm⟩

set_option maxHeartbeats 1350000 in
theorem generated_of_uniform
    (gen : ∀ z : V, ∃ (s : I → PointFn A.left) (i : I),
      L.IsSection s ∧ LandsIn (atGeneric U.expMap z) (L.opens i) ∧
      s i (of ℂ) (atGeneric U.expMap z) ≠ 0) :
    GeneratedPic A L.picClass := by
  choose s i hs hi hn using gen
  choose f hf using fun z j => ((hs z).1 j).exists_ofSection
  let W (z : V) : A.left.Opens := A.left.basicOpen (f z (i z))
  have hw (z : V) (K : Type) [Field K] (t : Spec (of K) ⟶ A.left) :
      t (IsLocalRing.closedPoint K) ∈ W z ↔
      LandsIn t (L.opens (i z)) ∧ s z (i z) (of K) t ≠ 0 := by
    constructor
    · intro h
      have h₀ : LandsIn t (L.opens (i z)) :=
        landsIn_iff_mem.mpr (A.left.basicOpen_le (f z (i z)) h)
      refine ⟨h₀,?_⟩
      rw [← hf z (i z) _ t h₀,← isUnit_iff_ne_zero,← landsIn_basicOpen h₀,landsIn_iff_mem]
      exact h
    · rintro ⟨h₀,h₁⟩
      change t _ ∈ A.left.basicOpen (f z (i z))
      rw [← landsIn_iff_mem,landsIn_basicOpen h₀,hf z (i z) _ t h₀,isUnit_iff_ne_zero]
      exact h₁
  have hcover : (Set.univ : Set A.left) ⊆ ⋃ z : V, (W z : Set A.left) := by
    intro x _
    by_contra hx
    let Z := (⋃ z : V, (W z : Set A.left))ᶜ
    have closed : IsClosed Z := (isOpen_iUnion (fun z => (W z).isOpen)).isClosed_compl
    obtain ⟨a,ha⟩ := New.exists_point_mem A closed.isLocallyClosed ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := U.surjective a
    have he : atGeneric U.expMap z = (U.expMap z).left := Category.id_comp _
    have hd : IsLocalRing.closedPoint ℂ = (default : Spec (of ℂ)) := Subsingleton.elim _ _
    apply ha
    refine Set.mem_iUnion.mpr ⟨z,?_⟩
    have hm := (hw z ℂ (atGeneric U.expMap z)).mpr ⟨hi z,hn z⟩
    rw [he,hd] at hm
    exact hm
  have : CompactSpace A.left := by
    have h := (inferInstance : QuasiCompact A.hom).isCompact_preimage Set.univ isOpen_univ
      isCompact_univ
    exact ⟨by simpa using h⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover (fun z => (W z : Set A.left))
    (fun z => (W z).isOpen) hcover
  obtain ⟨p,hp,_⟩ := L.exists_picClass_eq_pull_hyperplane (𝟙 A.left)
    (fun z : D => hs z.val) (by
      intro j K _ t ht
      rw [Category.comp_id] at ht ⊢
      obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hD (Set.mem_univ (t (IsLocalRing.closedPoint K))))
      obtain ⟨h₀,h₁⟩ := (hw z K t).mp hz'
      refine ⟨⟨z,hz⟩,fun h => h₁ ?_⟩
      rw [(hs z).2 _ j _ _ h₀ ht,h,mul_zero])
  exact ⟨D,_,ProjSpace.isLinearSystem_hyperplaneBundle.pull p,hp.symm⟩

end Colmez.Vacuum
