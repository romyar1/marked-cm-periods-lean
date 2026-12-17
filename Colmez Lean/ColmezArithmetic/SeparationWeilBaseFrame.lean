import ColmezArithmetic.SeparationWeilStagePrincipal
import ColmezArithmetic.StageBaseSigned
import ColmezArithmetic.StageBasePolarization

/-!
# The marked frame when the original direct image need not be free

The polarization is an identity of classes on the original scheme.
The normalized analytic frame is built on that scheme before choosing
any generator. Both therefore extend to the first field over which the
direct image is principal.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.Poincare
open IntegralSection Refinement
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {K T : Type} [Field K] [NumberField K] [Field T] [NumberField T] [Algebra K T]
    {n : ℕ} {C : HodgeChart K n} {σ : T →+* ℂ}
    [ModuleObj (𝓞 E) C.A] [ModuleObj (𝓞 E) (C.extend T).A]
    {d : Fin n → E →ₐ[ℚ] K} {d' : Fin n → E →ₐ[ℚ] T}
    {Λ Λ' : Submodule ℤ (Fin n → ℂ)}
    {U : CMExponential C.A d (σ.comp (algebraMap K T)) Λ}
    (U' : CMExponential (C.extend T).A d' σ Λ')
    {I : Type} {e : InfinitePlace E ≃ I} {i : I ≃ Fin n}
    {s : I → ℂ} {hs : ∀ j, s j ≠ 0} {J : Type} {M : LineBundle C.A.left J}
    {k : J} (Q : FiniteMarking U e i hs M k)
    (ha : ∀ v : InfinitePlace E, ∀ a : 𝓞 E, σ (algebraMap K T (d (i (e v)) a)) = Φ v a)
    (hΛ : Λ' = Λ)
    (hU : ∀ v, (U'.u v).left ≫ (C.projection T).left = (U.u v).left)
    (hc : IsGroupBaseChange (A := C.A) (B := (C.extend T).A) (R := 𝓞 E)
      (intBase K T) (C.projection T))

local notation "D" => diagonalLine (associated M) (characteristic E)

include Q ha in
omit [NumberField T] [ModuleObj (𝓞 E) (C.extend T).A] in
set_option maxHeartbeats 1600000 in
theorem FiniteMarking.polarization : Polarization (associated M) (𝓞 E) := by
  let G := SectionLine.trivial U
  let X := bareChart U e i hs G (Q.periods ha)
  have hn : X.Covers := bare_covers U e i hs G (Q.periods ha)
  exact associated_polarization X M hn Q.polarized

include Q ha hc in
set_option maxHeartbeats 1700000 in
theorem FiniteMarking.polarized_over
    (b : Module.Basis Unit (𝓞 T) ((C.extendLine T (D)).H0 (𝓞 T))) :
    (ofBasis (C.extendLine T (D)) b).Polarized (B := C.extend T) σ E := by
  have pol := FiniteMarking.polarization (E := E) (T := T) (σ := σ) (U := U) Q ha
  let q := isGroupBaseChange_counit (O := 𝓞 E) (A := (C.extend T).A) (specMap (complexMap σ))
  have eq : (C.extendLine T (D)).picClass = (D).picClass.pull (C.projection T).left :=
    (Pic.pull_picClass _ _).symm
  have hp : (C.extendLine T (D)).picClass.ParallelogramLaw := by
    rw [eq]
    exact Change.symmetric hc (pol.parallelogram _)
  refine ⟨Change.symmetric q hp,fun a Y x y => ?_⟩
  refine Change.adjoint q a (star a) (c := (C.extendLine T (D)).picClass) ?_ x y
  intro V v w
  rw [eq]
  refine Change.adjoint hc a (star a) ?_ v w
  intro Z z t
  rw [pol.pairing _ _ _ (characteristic_trace E),pol.pairing _ _ _ (characteristic_trace E),
    pol.adjoint]

include Q ha hΛ hU in
set_option maxHeartbeats 2200000 in
theorem FiniteMarking.signed_over
    (b : Module.Basis Unit (𝓞 T) ((C.extendLine T (D)).H0 (𝓞 T))) :
    Nonempty ((ofBasis (C.extendLine T (D)) b).SignedFrame (C.extend T) U' e i hs (squareIndex k)) := by
  let G := SectionLine.trivial U
  let X := bareChart U e i hs G (Q.periods ha)
  have hn : X.Covers := bare_covers U e i hs G (Q.periods ha)
  have act : X.Equivariant := bare_equivariant U e i hs G (Q.periods ha) ha
  have pol := FiniteMarking.polarization (E := E) (T := T) (σ := σ) (U := U) Q ha
  obtain ⟨F,hF⟩ := X.metric_of_pairing_along hn act (pol.parallelogram (characteristic E)) Q.pairing
  let f : Over.mk (complexBase (σ.comp (algebraMap K T))) ⟶ Over.mk (𝟙 (Spec (of (𝓞 K)))) :=
    Over.homMk _ (Category.comp_id _)
  have hi := (diagonal_inside M (characteristic E) Q.inside).comp f.left
  rw [← Over.comp_left,comp_zero] at hi
  have hz : LandsIn (X.e 0).left ((D).opens (squareIndex k)) := by rwa [map_zero]
  let F₀ := F.normalize (squareIndex k) hz
  have aut := X.signed_of_metric_along F₀ (characteristic E) hn act
    (F.normalize_metric _ hz hF) (characteristic_trace E) rfl
    (pol.graph (characteristic E) (characteristic_trace E))
  refine ⟨⟨?_, F₀.pull (C.projection T).left (ContinuousLinearMap.id ℂ _)
    (axis_projection (U := U) U' hU),?_,div_self (F.nonzero 0 _ hz),?_⟩⟩
  · intro z
    rw [hΛ]
    exact Q.periods ha z
  · exact (axis_inside (U := U) (e := e) (i := i) (hs := hs) U' hU (D) 0 _).mpr hz
  · intro l hl z j hj
    exact aut l hl z j ((axis_inside (U := U) (e := e) (i := i) (hs := hs) U' hU (D) z j).mp hj)

include Q hc in
set_option maxHeartbeats 1200000 in
theorem FiniteMarking.rigid_over :
    LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 T)))) ⟶ (C.extend T).A).left
      ((C.extendLine T (D)).opens (squareIndex k)) := by
  let q : Over.mk (intBase K T) ⟶ Over.mk (𝟙 (Spec (of (𝓞 K)))) :=
    Over.homMk (intBase K T) (Category.comp_id _)
  have hz : LandsIn (0 : Over.mk (intBase K T) ⟶ C.A).left ((D).opens (squareIndex k)) := by
    rw [← comp_zero q]
    exact LandsIn.comp (diagonal_inside M (characteristic E) Q.inside) q.left
  have he := hc.push_zero (Category.id_comp (intBase K T))
  rw [← he] at hz
  exact landsIn_preimage.mpr hz

end Colmez.Vacuum.Poincare
