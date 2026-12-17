/-
The affine-cover argument adapts Axiom Math's
New/Derivatives/Vacuum/JointStageNormalization.lean, lines 1932–1989,
revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
Here the base is an algebraically closed field and only field-valued
points are needed to identify the nonvanishing loci.
-/
import ColmezArithmetic.CanonicalTranslate
import Lib.Shimura.AbelianScheme.CubeAbelianGeometry
import Lib.Shimura.WeakNeron.TorsionPolarization.ProjectiveCoordinates

/-!
# A projective embedding from an affine nonvanishing locus

Quasi-compactness selects finitely many opposite translates. Their
product sections define a linear system with affine charts, so all
sufficiently large powers give projective embeddings.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CommRingCat New New.Variety
open New.WeakNeron.TorsionPolarization
open scoped Classical MonoidalCategory
namespace Colmez.Projectivity
variable {k : Type} [Field k] [IsAlgClosed k] {B : Over (Spec (of k))} [IsAbelianScheme B]
    {I : Type} (D : LineBundle B.left I)

set_option maxHeartbeats 1200000 in
theorem finite_system (hloc : ∀ o : 𝟙_ _ ⟶ B, ∃ (w : D.H0 k) (W : B.left.Opens),
    IsAffineOpen W ∧ FieldLocus D w W ∧ LandsIn o.left W) :
    ∃ (J : Type) (_ : Finite J) (C : LineBundle B.left J),
      C.IsLinearSystem ∧ C.picClass = D.picClass ∧ ∀ j, IsAffineOpen (C.opens j) := by
  choose w W ha hv hit using hloc
  let Pt := 𝟙_ (Over (Spec (of k))) ⟶ B
  have cover (x : B.left) : x ∈ ⨆ o : Pt, W o := by
    by_contra hx
    obtain ⟨o,ho⟩ := exists_point_mem B (⨆ o : Pt, W o).isOpen.isClosed_compl.isLocallyClosed
      ⟨x,hx⟩
    apply ho
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨o,?_⟩
    rw [Subsingleton.elim (default : Spec (of k)) (IsLocalRing.closedPoint k)]
    exact landsIn_iff_mem.mp (hit o)
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun o : Pt => (W o : Set B.left)) (fun o => (W o).isOpen)
    (fun x _ => Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp (cover x)))
  have hc : TopologicalSpace.IsOpenCover (fun o : T => W o.val) := top_unique fun x _ => by
    obtain ⟨o,ho⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
    obtain ⟨hoT,hxo⟩ := Set.mem_iUnion.mp ho
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨o,hoT⟩,hxo⟩
  have gen : ∀ (i : I) (K : Type) [Field K] (t : Spec (of K) ⟶ B.left),
      LandsIn (t ≫ 𝟙 B.left) (D.opens i) → ∃ o : T, (w o.val).val i _ (t ≫ 𝟙 B.left) ≠ 0 := by
    intro i K _ t ht
    rw [Category.comp_id] at ht ⊢
    obtain ⟨o,ho⟩ := exists_landsIn_of_isOpenCover hc t
    exact ⟨o,((hv o.val i K t ht).mp ho).ne_zero⟩
  obtain ⟨f,hf,coord⟩ := D.exists_picClass_eq_pull_hyperplane (𝟙 B.left)
    (fun o : T => (w o.val).property.1) gen
  let C := (ProjSpace.hyperplaneBundle T).pull f
  refine ⟨T,inferInstance,C,ProjSpace.isLinearSystem_hyperplaneBundle.pull f,hf.symm,?_⟩
  intro o
  have he : C.opens o = W o.val := by
    ext x
    obtain ⟨i,hi⟩ := D.exists_landsIn (B.left.fromSpecResidueField x)
    have hx (V : B.left.Opens) : x ∈ (V : Set B.left) ↔
        LandsIn (B.left.fromSpecResidueField x) V := by
      rw [landsIn_iff_mem]
      exact iff_of_eq (congrArg (· ∈ V) (B.left.fromSpecResidueField_apply x _).symm)
    rw [hx (C.opens o),hx (W o.val),
      (coord i _ (B.left.fromSpecResidueField x) hi).landsIn_iff_isUnit o]
    exact (hv o.val i _ (B.left.fromSpecResidueField x) hi).symm
  rw [he]
  exact ha _

theorem powers_embed (s : D.H0 k) (U : B.left.Opens) (hp : D.picClass.ParallelogramLaw)
    (hs : NonvanishingOn D s.val U) (ha : IsAffineOpen U) (hn : (U : Set B.left).Nonempty) :
    ∃ (J : Type) (_ : Finite J) (H : LineBundle B.left J),
      H.IsProjEmbedding B.hom ∧ H.picClass.ParallelogramLaw := by
  have : IsIntegral B.left := IsAbelianScheme.isIntegral_over_field B
  obtain ⟨J,hJ,C,hc,hc',ha'⟩ := finite_system (D.pow 2) (affine_near_point D s U hp hs ha hn)
  obtain ⟨n,h⟩ := exists_projective_powers_of_affine_system B C hc ha'
  obtain ⟨K,hK,H,hH,he⟩ := h n le_rfl
  refine ⟨K,hK,H,he,?_⟩
  rw [hH,hc',LineBundle.picClass_pow,smul_smul]
  intro T x y
  have hr := congrArg ((n * 2 : ℕ) • ·) (hp x y)
  simpa only [Pic.atPoint,map_nsmul,smul_add,smul_comm (n * 2) 2] using hr

end Colmez.Projectivity
