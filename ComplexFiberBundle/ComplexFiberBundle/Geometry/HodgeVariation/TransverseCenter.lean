import ComplexFiberBundle.Geometry.HodgeVariation.OrbitSolutionLift
import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G H N P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    {F : (G × H) × N → N} {F₁ : H × P → P} {j : P →L[ℂ] N}
    {A : G × (H × P) → (G × H) × N}
    {T : Parameter} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Complex differentiability after applying a complex projection which
kills the real Cauchy–Riemann defect. -/
theorem projected_derivative {B X Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : B → X} {x : B} {r : X → Y} {L : X →L[ℂ] Y}
    (df : DifferentiableAt ℝ f x) (dr : HasFDerivAt r L (f x))
    (hd : ∀ v, L (Complex.I • fderiv ℝ f x v - fderiv ℝ f x (Complex.I • v)) = 0) :
    DifferentiableAt ℂ (r ∘ f) x := by
  let d := (L.restrictScalars ℝ).comp (fderiv ℝ f x)
  have h (v : B) : d (Complex.I • v) = Complex.I • d v := by
    have he := hd v
    rw [map_sub,map_smul,sub_eq_zero] at he
    exact he.symm
  let D : B →L[ℂ] Y := {
    toFun := d
    map_add' := map_add _
    map_smul' := by
      intro z v
      change d (z • v) = z • d v
      have hb (u : ℝ) (b : B) : (u : ℂ) • b = u • b := IsScalarTower.algebraMap_smul ℂ u b
      have hy (u : ℝ) (y : Y) : (u : ℂ) • y = u • y := IsScalarTower.algebraMap_smul ℂ u y
      rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,
        hb,hb,hy,hy,map_add,map_smul,map_smul,h]
    cont := d.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := D)
    ((dr.restrictScalars ℝ).comp x df.hasFDerivAt) rfl).differentiableAt

/-- Only local values on the actual family enter the test, and the
transverse readout is differentiated within the high equation locus. -/
theorem transverse_center (h : Levels F F₁ j) (a : Action F F₁ j A)
    {u : T.Pts → Option V} (x : T.Pts) {Y : Coord T.dim → (G × H) × N}
    (hy : DifferentiableAt ℝ Y x.val) (hz : Y x.val = 0)
    (hs : ∀ᶠ y in 𝓝 x, F (Y y.val) = 0)
    (hd : ∀ v, ∃ g : G,
      Complex.I • fderiv ℝ Y x.val v - fderiv ℝ Y x.val (Complex.I • v) = ((g,0),0))
    {t : H × P → V} (ht : DifferentiableWithinAt ℂ t {z | F₁ z = 0} 0)
    (hu : ∀ᶠ p : T.Pts × (G × (H × P)) in 𝓝 (x,0),
      F₁ p.2.2 = 0 → Y p.1.val = A p.2 → u p.1 = some (t p.2.2)) :
    ∃ f : Coord T.dim → V, DifferentiableAt ℂ f x.val ∧
      ∀ᶠ y in 𝓝 x, u y = some (f y.val) := by
  obtain ⟨l,hl,cl,dl,hr⟩ := orbit_lift h a
  let r := fun z => (l z).2
  let L := (ContinuousLinearMap.inl ℂ H P).comp
    ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N))
  have dr : HasFDerivAt r L (Y x.val) := by rw [hz]; exact dl
  have dy : DifferentiableAt ℂ (r ∘ Y) x.val := by
    apply projected_derivative hy dr
    intro v
    obtain ⟨g,hg⟩ := hd v
    rw [hg]
    rfl
  have ty : Tendsto Y (𝓝 x.val) (𝓝 0) := by
    simpa only [ContinuousAt,hz] using hy.continuousAt
  have ts : ∀ᶠ z in 𝓝 x.val, (r ∘ Y) z ∈ {z | F₁ z = 0} :=
    (ty.eventually hr).mono fun _ h' => h'.1
  have he : (0 : H × P) = (r ∘ Y) x.val := by simp [r,hz,hl]
  have df := ht.hasFDerivWithinAt.comp_hasFDerivAt_of_eq x.val dy.hasFDerivAt ts he
  refine ⟨t ∘ (r ∘ Y),df.differentiableAt,?_⟩
  have tv : ContinuousAt (fun y : T.Pts => y.val) x := continuous_subtype_val.continuousAt
  have tl : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hl] using cl
  have ti : Tendsto (fun y : T.Pts => (y,l (Y y.val))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds (tl.comp (ty.comp tv))
  filter_upwards [hs,(ty.comp tv).eventually hr,ti.eventually hu] with y h₁ h₂ h₃
  exact h₃ h₂.1 (h₂.2 h₁)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
