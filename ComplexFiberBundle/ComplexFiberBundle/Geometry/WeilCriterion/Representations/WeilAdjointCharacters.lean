import ComplexFiberBundle.Geometry.WeilCriterion.WeilConnectionForms
import Mathlib.RingTheory.Artinian.Module

/-! # Principal connection forms from the adjoint and character forms -/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil

/-- A jointly separating family of linear maps on a finite-dimensional
space contains a finite jointly separating subfamily. -/
theorem exists_finset_separating_with {K M V W Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (ad : V →ₗ[K] W) (d : M → V →ₗ[K] Z)
    (separates : ∀ v, ad v = 0 → (∀ χ, d χ v = 0) → v = 0) :
    ∃ s : Finset M, Function.Injective (fun v => (ad v, fun χ : s => d χ.val v)) := by
  classical
  let L (s : Finset M) : Submodule K V := LinearMap.ker ad ⊓ s.inf (fun χ => LinearMap.ker (d χ))
  have wf : WellFounded ((· < ·) : Submodule K V → Submodule K V → Prop) :=
    wellFounded_lt
  obtain ⟨N, ⟨s, rfl⟩, minimal⟩ := wf.has_min (Set.range L) ⟨L ∅,⟨∅,rfl⟩⟩
  have narrow (χ : M) : L (insert χ s) = L s := by
    have le' : L (insert χ s) ≤ L s := by
      dsimp only [L]
      rw [Finset.inf_insert]
      exact inf_le_inf_left _ inf_le_right
    rcases lt_or_eq_of_le le' with lt | eq
    · exact (minimal _ ⟨insert χ s,rfl⟩ lt).elim
    · exact eq
  have trivial : L s = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    apply separates _ ((Submodule.mem_inf.mp hv).1)
    intro χ
    have mem : v ∈ L (insert χ s) := narrow χ ▸ hv
    change v ∈ LinearMap.ker ad ⊓ (insert χ s).inf (fun a => LinearMap.ker (d a)) at mem
    rw [Finset.inf_insert] at mem
    exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp mem).2).1
  let map := ad.prod (LinearMap.pi fun χ : s => d χ.val)
  refine ⟨s,?_⟩
  change Function.Injective map
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  apply (show L s ≤ ⊥ by rw [trivial])
  have zero := LinearMap.mem_ker.mp hv
  refine Submodule.mem_inf.mpr ⟨congrArg Prod.fst zero,?_⟩
  rw [Finset.inf_eq_iInf]
  apply (Submodule.mem_iInf _).mpr
  intro χ
  apply (Submodule.mem_iInf _).mpr
  intro hχ
  exact LinearMap.mem_ker.mpr (congrFun (congrArg Prod.snd zero) ⟨χ,hχ⟩)

section Products

variable {R A B : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private theorem semisimple_prod [IsSemisimpleModule R A] [IsSemisimpleModule R B] :
    IsSemisimpleModule R (A × B) := by
  let sub : Bool → Submodule R (A × B) := fun i =>
    if i then LinearMap.range (LinearMap.inl R A B) else LinearMap.range (LinearMap.inr R A B)
  apply isSemisimpleModule_of_isSemisimpleModule_submodule' (p := sub)
  · intro i
    cases i
    · exact IsSemisimpleModule.range (LinearMap.inr R A B)
    · exact IsSemisimpleModule.range (LinearMap.inl R A B)
  · apply top_unique
    rintro ⟨a,b⟩ _
    have h₁ : (a,0) ∈ ⨆ i, sub i := (le_iSup sub true) ⟨a,rfl⟩
    have h₂ : (0,b) ∈ ⨆ i, sub i := (le_iSup sub false) ⟨b,rfl⟩
    simpa using Submodule.add_mem _ h₁ h₂

end Products

section Scalar

variable {G : Type*} [Group G]
local notation "R" => MonoidAlgebra ℂ G

/-- A one-dimensional complex representation is simple over the
complex group algebra. -/
private theorem simple_character_line [Module R ℂ] [IsScalarTower ℂ R ℂ] :
    IsSimpleModule R ℂ := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance,?_⟩
  intro z hz w
  refine ⟨algebraMap ℂ R (w / z),?_⟩
  change algebraMap ℂ R (w / z) • z = w
  rw [IsScalarTower.algebraMap_smul R, smul_eq_mul, div_mul_cancel₀ _ hz]

end Scalar

section Forms

variable {G ι S B P H M : Type*} [Group G] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace S] [ChartedSpace B S]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

variable [Module (MonoidAlgebra ℂ G) P] [Module (MonoidAlgebra ℂ G) H]
  [Module (MonoidAlgebra ℂ G) ℂ]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) P] [IsScalarTower ℂ (MonoidAlgebra ℂ G) H]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) ℂ]
  [IsSemisimpleModule (MonoidAlgebra ℂ G) H] [FiniteDimensional ℂ B]
  {O : ι → TopologicalSpace.Opens S} {g : ι → ι → S → G}
  {J : ι → ι → S → B →L[ℂ] B} {shift : ι → ι → S → B → P}

local notation "R" => MonoidAlgebra ℂ G

/-- The adjoint connection forms and the character-line connection
forms together give principal forms. The hypothesis on the
differentials is joint separation of the adjoint kernel. -/
theorem principalForms_iff_adjoint_and_characters
    (ad : P →ₗ[R] H) (dχ : M → P →ₗ[R] ℂ)
    (separates : ∀ v, ad v = 0 → (∀ χ, dχ χ v = 0) → v = 0) :
    Nonempty (ConnectionForms O g J shift) ↔
      Nonempty (ConnectionForms O g J (fun i j s v => ad (shift i j s v))) ∧
      ∀ χ, Nonempty (ConnectionForms O g J (fun i j s v => dχ χ (shift i j s v))) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨a.map ad⟩,fun χ => ⟨a.map (dχ χ)⟩⟩
  · rintro ⟨⟨a⟩,chars⟩
    obtain ⟨s,injective⟩ := exists_finset_separating_with (ad.restrictScalars ℂ)
      (fun χ => (dχ χ).restrictScalars ℂ) separates
    classical
    letI : IsSimpleModule R ℂ := simple_character_line
    letI hline : IsSemisimpleModule R ℂ := by
      apply IsSemisimpleModule.of_sSup_simples_eq_top
      exact top_unique (le_sSup (show IsSimpleModule R (⊤ : Submodule R ℂ) from
        IsSimpleModule.congr Submodule.topEquiv))
    letI : ∀ χ : ↥s, IsSemisimpleModule R ℂ := fun _ => hline
    letI : IsSemisimpleModule R (DirectSum (↥s) (fun _ => ℂ)) := by
      change IsSemisimpleModule R (DFinsupp (fun _ : ↥s => ℂ))
      infer_instance
    letI : IsSemisimpleModule R (s → ℂ) := by
      let e := DirectSum.linearEquivFunOnFintype R (↥s) (fun _ : s => ℂ)
      exact IsSemisimpleModule.congr e.symm
    letI : IsSemisimpleModule R (H × (s → ℂ)) := semisimple_prod
    let T := ad.prod (LinearMap.pi fun χ : s => dχ χ.val)
    let b (χ : s) := (chars χ.val).some
    let D (i : ι) (x : S) : B →L[ℂ] H × (s → ℂ) :=
      (a.coeff i x).prod (ContinuousLinearMap.pi fun χ : s => (b χ).coeff i x)
    let assemble : ((B →L[ℂ] H) × (s → B →L[ℂ] ℂ)) →ₗ[ℂ] (B →L[ℂ] H × (s → ℂ)) :=
      { toFun := fun p => p.1.prod (ContinuousLinearMap.pi p.2)
        map_add' := by intro x y; ext v <;> rfl
        map_smul' := by intro c p; ext v <;> rfl }
    let Tassemble := assemble.toContinuousLinearMap
    have hol (i : ι) : MDifferentiableOn 𝓘(ℂ,B) 𝓘(ℂ,B →L[ℂ] H × (s → ℂ)) (D i) (O i) := by
      intro x hx
      have hχ (χ : s) := (b χ).hol i x hx
      have hpi : MDifferentiableWithinAt 𝓘(ℂ,B) 𝓘(ℂ,s → B →L[ℂ] ℂ)
          (fun y => fun χ : s => (b χ).coeff i y) (O i) x := by
        rw [mdifferentiableWithinAt_iff']
        refine ⟨continuousWithinAt_pi.mpr (fun χ => (hχ χ).continuousWithinAt), ?_⟩
        simp only [mfld_simps, Function.comp_def]
        apply differentiableWithinAt_pi.mpr
        intro χ
        simpa only [mfld_simps, Function.comp_def] using (mdifferentiableWithinAt_iff' _ _ _).mp (hχ χ) |>.2
      exact Tassemble.differentiable.comp_mdifferentiableWithinAt ((a.hol i x hx).prodMk_space hpi)
    have affine (i j : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) (v : B) :
        D j x (J i j x v) =
          MonoidAlgebra.of ℂ G (g i j x) • D i x v + T (shift i j x v) := by
      apply Prod.ext
      · exact a.overlap i j x hi hj v
      · funext χ
        exact (b χ).overlap i j x hi hj v
    exact (connectionForms_iff_of_semisimple T injective).mpr ⟨⟨D,hol,affine⟩⟩

/-- The numerical character condition follows when degree zero
characterizes connection forms for each associated line. -/
theorem principalForms_iff_adjoint_and_character_degree
    (ad : P →ₗ[R] H) (dχ : M → P →ₗ[R] ℂ)
    (separates : ∀ v, ad v = 0 → (∀ χ, dχ χ v = 0) → v = 0)
    (degree : M → ℤ)
    (lineCriterion : ∀ χ, Nonempty (ConnectionForms O g J
      (fun i j s v => dχ χ (shift i j s v))) ↔ degree χ = 0) :
    Nonempty (ConnectionForms O g J shift) ↔
      Nonempty (ConnectionForms O g J (fun i j s v => ad (shift i j s v))) ∧
      ∀ χ, degree χ = 0 :=
  (principalForms_iff_adjoint_and_characters ad dχ separates).trans
    (and_congr_right fun _ => forall_congr' lineCriterion)

end Forms

end NonlinearHodge.PaperGeometry.Weil