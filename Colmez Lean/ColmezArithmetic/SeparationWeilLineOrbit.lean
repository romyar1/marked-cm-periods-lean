/-
The proof adapts Axiom Math c578e9b1, Apache-2.0,
New/Derivatives/Vacuum/SignedLineNumberFieldDescent.lean, lines 562–658.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.SeparationWeilComplexLine
import New.Derivatives.Vacuum.SignedLineNumberFieldDescent

/-!
# Countability of the orbit of the signed class
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField Complex New New.Space New.Variety New.ThetaTori
  New.CartierDescent ERH.VacuumDescent ERH.VacuumDescent.AppellHumbertLine ERH.VacuumDescent.CubicalFibreModel
namespace Colmez.SignedLine
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {Q : Over (Spec (.of ℂ))} [IsAbelianScheme Q]
    {v : Uniformisation Q (InfinitePlace E × Unit → ℂ)}

variable [ModuleObj (𝓞 E) Q]
    {K : IntermediateField ℚ ℂ} {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    {I : Type} {L : LineBundle Q.left I} {J : Type} [Finite J] {N : LineBundle Q.left J}

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2500000 in
theorem countable (S : SignedLine v L) (lat : v.lattice = realLattice E Unit)
    (emb : N.IsProjEmbedding Q.hom) (par : N.picClass.ParallelogramLaw)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p) :
    (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦
      (L.pull (baseChangeAut hp.isPullback σ).hom).picClass).Countable := by
  classical
  have hquot := S.quotient
  have hpar := S.parallelogram
  have hL_sym : (L.pull (-𝟙 Q).left).picClass = L.picClass :=
    LineBundle.picClass_eq_iff.mpr S.symmetric
  obtain ⟨J_u, K_d, hJu_fin, hKd_fin, U, D, a₃, a₂, ⟨c₃⟩, ⟨c₂⟩, hL_sub⟩ := hquot
  have hD_cls : D.picClass = 2 • L.picClass := by
    obtain ⟨B₀, χ₀, a₀, aux, hpos₀⟩ := v.appell_humbert emb par
    let H := fockForm (InfinitePlace E × Unit)
    let ψ := canonicalMultiplier H (cmActionFock E Unit (traceOneStarInt E))
    have target : IsAppellHumbert (L := v.lattice) H ψ :=
      lat ▸ isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)
    have : IsPosRiemann H := isPosRiemann_fockForm
    obtain ⟨_, _, S₆, _, c₆, ran₆⟩ := exists_algebraic_theta_power v aux par target 6 (by decide)
    have upper : (U.pow 2).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₃.pow 2).isLinearSystem (c₃.pow 2).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₃.pow 2).mem_thetaSpace i)
    have lower : (D.pow 3).picClass = S₆.picClass :=
      class_eq_of_complete v c₆ ran₆ (c₂.pow 3).isLinearSystem (c₂.pow 3).hasFieldCoords
        (fun i ↦ by simpa only [← pow_mul, ← mul_smul, Nat.reduceMul] using (c₂.pow 3).mem_thetaSpace i)
    have equal := lower.trans upper.symm
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow] at equal
    rw [hL_sub]
    linear_combination (norm := module) equal
  have hU_cls : U.picClass = 3 • L.picClass := by
    have : U.picClass = L.picClass + D.picClass := by
      rw [hL_sub]; abel
    rw [this, hD_cls]
    module
  let N₀ := N
  have hneg_pb : IsPullback (-𝟙 Q).left Q.hom Q.hom (𝟙 (Spec (CommRingCat.of ℂ))) := by
    have hiso : IsIso (-𝟙 Q).left := by
      refine ⟨⟨(-𝟙 Q).left, ?_, ?_⟩⟩
      · rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
      · rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
    exact IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  have hN₀_neg_emb : (N₀.pull (-𝟙 Q).left).IsProjEmbedding Q.hom :=
    isProjEmbedding_pull_of_isPullback hneg_pb emb
  let N_sym := N₀.mul (N₀.pull (-𝟙 Q).left)
  have hN_sym_emb : N_sym.IsProjEmbedding Q.hom :=
    isProjEmbedding_mul_isLinearSystem emb hN₀_neg_emb.isLinearSystem
  have hN_sym_par : N_sym.picClass.ParallelogramLaw := by
    intro T x y
    have h1 := par x y
    have h2 := par (-x) (-y)
    have hpull_neg (z : T ⟶ Q) :
        (N₀.pull (-𝟙 Q).left).picClass.pull z.left = N₀.picClass.pull (-z).left := by
      rw [← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left,
          AddGrpObj.comp_neg, Category.comp_id]
    have hneg_add : -(x + y) = -x + -y := neg_add x y
    have hneg_sub : -(x - y) = -x - -y := by abel
    dsimp only [Pic.atPoint] at h1 h2 ⊢
    simp only [N_sym, LineBundle.picClass_mul, map_add, hpull_neg, hneg_add, hneg_sub, neg_zero]
    linear_combination (norm := module) h1 + h2
  have hN_sym_sym : (N_sym.pull (-𝟙 Q).left).picClass = N_sym.picClass := by
    have hinv : (-𝟙 Q).left ≫ (-𝟙 Q).left = 𝟙 Q.left := by
      rw [← Over.comp_left, AddGrpObj.comp_neg, AddGrpObj.neg_comp, neg_neg, Category.id_comp]; rfl
    change ((N₀.pull (-𝟙 Q).left).mul ((N₀.pull (-𝟙 Q).left).pull (-𝟙 Q).left)).picClass =
      (N₀.mul (N₀.pull (-𝟙 Q).left)).picClass
    rw [LineBundle.picClass_mul, LineBundle.picClass_mul, ← LineBundle.pull_comp, hinv,
        LineBundle.pull_id, add_comm]
  have hpar_nsmul (n : ℕ) : (n • L.picClass).ParallelogramLaw := by
    intro T x y
    have h := congrArg (n • ·) (hpar x y)
    simpa only [Pic.atPoint, map_nsmul, smul_add, smul_comm n 2] using h
  have hsym_nsmul (n : ℕ) : (n • L.picClass).pull (-𝟙 Q).left = n • L.picClass := by
    rw [map_nsmul, Pic.pull_picClass, hL_sym]
  let M₁ := N_sym.mul U
  let M₂ := N_sym.mul D
  have hM₁_mem : M₁.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₁, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₃.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hU_cls ▸ hpar_nsmul 3 x y
      simp only [M₁, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hU_cls, hsym_nsmul 3]
  have hM₂_mem : M₂.picClass ∈ SymProjPar Q := by
    refine ⟨_, inferInstance, M₂, rfl, isProjEmbedding_mul_isLinearSystem hN_sym_emb c₂.isLinearSystem,
      ?_, ?_⟩
    · intro T x y
      have h1 := hN_sym_par x y
      have h2 := hD_cls ▸ hpar_nsmul 2 x y
      simp only [M₂, LineBundle.picClass_mul, Pic.atPoint, map_add] at h1 h2 ⊢
      linear_combination (norm := module) h1 + h2
    · rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, Pic.pull_picClass, hN_sym_sym,
          hD_cls, hsym_nsmul 2]
  have hL_diff : L.picClass = M₁.picClass - M₂.picClass := by
    simp only [M₁, M₂, LineBundle.picClass_mul, hL_sub]
    abel
  exact countable_orbit_of_symProjPar_sub hp v hM₁_mem hM₂_mem hL_diff

end Colmez.SignedLine
