import ComplexFiberBundle.Geometry.HodgeVariation.SliceLocalProduct
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitCoordinates
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open TwoLevelSlice

variable {E G P N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    {d : ℕ}
variable {F : (G × (Fin d → ℂ)) × N → N} {F₁ : (Fin d → ℂ) × P → P} {j : P →L[ℂ] N}
    {A : G × ((Fin d → ℂ) × P) → (G × (Fin d → ℂ)) × N}
    {O : Set E}
    (I : (G × (Fin d → ℂ)) × N →L[ℂ] E) (L : E →L[ℂ] (G × (Fin d → ℂ)) × N)
omit [CompleteSpace E] [CompleteSpace G] [CompleteSpace P] [CompleteSpace N] in
/-- A split equation and its higher-order restriction supply the
embedded tangent and the complex slice inside the measured space. -/
theorem immersion_of_equation (hl : Function.LeftInverse L I)
    (ht : range (fun g : G => I ((g,0),0)) = closure O)
    (ha : Action F F₁ j A) {φ : (Fin d → ℂ) → P} (hz : φ 0 = 0)
    (hs : ContDiffAt ℂ 1 φ 0) (hd : HasFDerivAt φ (0 : (Fin d → ℂ) →L[ℂ] P) 0) :
    Immersion O (I ∘ orbit A φ) := by
  obtain ⟨h₀,h₁,h₂⟩ := ha.deriv_action hz hs hd
  let B := (I.restrictScalars ℝ).comp (ContinuousLinearMap.inl ℝ (G × (Fin d → ℂ)) N)
  have hB : HasFDerivAt (I ∘ orbit A φ) B 0 :=
    (I.restrictScalars ℝ).hasFDerivAt.comp 0 h₂
  have he : fderiv ℝ (I ∘ orbit A φ) 0 = B := hB.fderiv
  refine ⟨by simp [h₀],(I.restrictScalars ℝ).contDiff.contDiffAt.comp 0 h₁,
    ?_,?_,?_,?_⟩
  · let J := (ContinuousLinearMap.inl ℂ (G × (Fin d → ℂ)) N).comp (ContinuousLinearMap.inr ℂ G (Fin d → ℂ))
    have di : HasFDerivAt (fun y : (Fin d → ℂ) => ((0 : G),y))
        (ContinuousLinearMap.inr ℝ G (Fin d → ℂ)) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : (Fin d → ℂ))).prodMk (hasFDerivAt_id (0 : (Fin d → ℂ)))
    exact (hasFDerivAt_of_restrictScalars ℝ (f' := I.comp J)
      (hB.comp (f := fun y : (Fin d → ℂ) => ((0 : G),y)) 0 di) rfl).differentiableAt
  · rw [he]
    exact fun x y h => congrArg Prod.fst (hl.injective (show I (x,0) = I (y,0) from h))
  · rw [he]
    have hr : range B = {x : E | I ((L x).1,0) = x} := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        change I ((L (I (y,0))).1,0) = I (y,0)
        rw [hl (y,0)]
      · exact fun hx => ⟨(L x).1,hx⟩
    rw [hr]
    exact isClosed_eq (I.continuous.comp (L.continuous.fst.prodMk continuous_const)) continuous_id
  · rw [he]
    exact ht

variable {X : Type*} {q : X} {R : E → X → Prop}

omit [CompleteSpace E] in
/-- Construct the local quotient product from the split equations.
The input about smooth representatives and labels refers to individual
points only, and no openness of the action is assumed. -/
theorem product_of_equations (hl : Function.LeftInverse L I)
    (ht : range (fun g : G => I ((g,0),0)) = closure O)
    (h : Levels F F₁ j) (ha : Action F F₁ j A)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : (Fin d → ℂ) × P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, F₁ z.2 = 0 → ∀ x, R (I (A z)) x → π z.2 = x) :
    ∃ (φ : (Fin d → ℂ) → P) (C : LocalProduct O R q), φ 0 = 0 ∧ ContDiffAt ℂ 1 φ 0 ∧
      (∀ᶠ y in 𝓝 0, F₁ (y,φ y) = 0) ∧
      ∃ e : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ), ∀ y, C.label y = π (e y,φ (e y)) := by
  obtain ⟨φ,c,hφ,hc,sc,_,_,hinv⟩ := orbit_coordinates h ha
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hφ
  have cov : ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 0, (∃ x, R y x) → y ∈ (I ∘ orbit A φ) '' U := by
    intro U hu
    have ht₀ : Tendsto c (𝓝 0) (𝓝 0) := by simpa [ContinuousAt,hc] using sc.continuousAt
    have ht₁ : Tendsto L (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,map_zero] using (L.continuous.continuousAt (x := 0))
    filter_upwards [hr,ht₁.eventually hinv,(ht₀.comp ht₁).eventually hu] with y hy hin hy'
    rintro ⟨x,hx⟩
    exact ⟨c (L y),hy',(congrArg I (hin (hy x hx).2)).symm.trans (hy x hx).1⟩
  let k := fun v : G × (Fin d → ℂ) => (v.1,v.2,φ v.2)
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    have he : k 0 = 0 := by simp [k,h₀]
    have hh : ContinuousAt k 0 :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk
        (h₁.continuousAt.comp (f := (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ))) continuousAt_snd))
    simpa only [ContinuousAt,he] using hh
  have hs : Tendsto (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ)) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hlabel : ∀ᶠ v in 𝓝 0, ∀ x, R (I (orbit A φ v)) x → π (v.2,φ v.2) = x := by
    filter_upwards [hk.eventually hq,hs.eventually h₃] with v hv hv'
    exact hv hv'
  let C : LocalProduct O R q := {
    GroupModel := G
    ng := inferInstance
    rg := inferInstance
    cg := inferInstance
    d := d
    act := I ∘ orbit A φ
    chart := immersion_of_equation I L hl ht ha h₀ h₁ h₂
    label := fun y => π (y,φ y)
    origin := by rw [h₀]; exact hπ
    cover := cov
    quotient := hlabel }
  exact ⟨φ,C,h₀,h₁,h₃,ContinuousLinearEquiv.refl ℂ (Fin d → ℂ),fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
