import ComplexFiberBundle.Geometry.HodgeVariation.DiskArrayDomains
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Z ι α : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}

abbrev Component (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] :=
  Fin (Module.finrank ℂ ((ℂ × Z) × Z))

def projection (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    (a : Component Z) : (ℂ × Z) × Z →L[ℂ] ℂ :=
  ((Module.finBasis ℂ ((ℂ × Z) × Z)).coord a).toContinuousLinearMap

abbrev FullArray (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {α : Type*} [Fintype α] {W : α → Set ℂ} (μ : ∀ a, Measure (W a)) (n : ℕ) :=
  JetSpace (W := fun a : α × Component Z => W a.1) (fun a => μ a.1) n

def FullRows (i : α → ι) (y : FullArray Z μ n) (f : ι → ℂ → (ℂ × Z) × Z) : Prop :=
  Rows (W := fun a : α × Component Z => W a.1) (μ := fun a => μ a.1)
    (fun a => i a.1) (fun a => projection Z a.2) y f

theorem FullRows.congr {i : α → ι} {f g : ι → ℂ → (ℂ × Z) × Z}
    {y y' : FullArray Z μ n} (hf : FullRows i y f) (hg : FullRows i y' g)
    (he : ∀ a, ∀ z ∈ W a, ∀ᶠ w in 𝓝 z, f (i a) w = g (i a) w) : y = y' := by
  ext a r
  filter_upwards [hf a r,hg a r] with z h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply spatial_congr
  filter_upwards [he a.1 z.val z.property] with w hw
  exact congrArg (projection Z a.2) hw

theorem FullRows.eq [∀ a, Measure.IsOpenPosMeasure (μ a)]
    {i : α → ι} {f g : ι → ℂ → (ℂ × Z) × Z} {y : FullArray Z μ n}
    (hf : FullRows i y f) (hg : FullRows i y g)
    (cf : ∀ a, ContinuousOn (f (i a)) (W a)) (cg : ∀ a, ContinuousOn (g (i a)) (W a))
    (a : α) {x : ℂ} (hx : x ∈ W a) :
    f (i a) x = g (i a) x := by
  apply (Module.finBasis ℂ ((ℂ × Z) × Z)).ext_elem_iff.mpr
  intro k
  let r : Index n := ⟨0,fun _ => false⟩
  let p := projection Z k
  have he : (fun z : W a => p (f (i a) z.val)) =ᵐ[μ a] fun z : W a => p (g (i a) z.val) := by
    filter_upwards [hf (a,k) r,hg (a,k) r] with z hz hz'
    exact hz.symm.trans hz'
  have hm := Measure.eq_of_ae_eq he (p.continuous.comp (cf a).domRestrict)
    (p.continuous.comp (cg a).domRestrict)
  exact congrFun hm ⟨x,hx⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
