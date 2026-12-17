import ComplexFiberBundle.Geometry.HodgeVariation.MarkedGaugeCoordinates

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

variable {A α : Type*} [Group A] [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} {n : ℕ}
variable {P B : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {Γ E X M : Type*} [Zero M] [Finite Γ]
    [∀ a, IsFiniteMeasure (μ a)]
    {a : B × P → E} {f : P → M}

private theorem tendsto_varying_index (τ : Γ → P → P)
    (hτ : ∀ γ, Tendsto (τ γ) (𝓝[{x | f x = 0}] 0) (𝓝 0))
    {u : ℕ → P} (hu : Tendsto u atTop (𝓝 0)) (hf : ∀ i, f (u i) = 0)
    (γ : ℕ → Γ) :
    Tendsto (fun i => τ (γ i) (u i)) atTop (𝓝 0) := by
  have ht : Tendsto u atTop (𝓝[{x | f x = 0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall hf⟩
  intro V hV
  have he : ∀ᶠ i in atTop, ∀ k, τ k (u i) ∈ V :=
    Filter.eventually_all.mpr fun k => (hτ k).comp ht hV
  exact he.mono fun i hi => hi (γ i)

/-- A convergent sequence of isomorphisms gives arbitrarily small genuine
group parameters. The stabilizer used for normalization need not be constant
along the subsequence. The action is tested only on the actual chart rows. -/
theorem near_by_gauge_jets (C : GaugeCoordinates A μ n) (T : C.model →L[ℂ] B)
    (σ : Γ → A) (τ : Γ → P → P)
    (hτ : ∀ γ, Tendsto (τ γ) (𝓝[{x | f x = 0}] 0) (𝓝 0))
    (pull : A → P → E) (π : P → X)
    (ha : ∀ᶠ z : B × P in 𝓝 0, ∀ g ∈ C.dom,
      T (C.parameter g) = z.1 → a z = pull g z.2)
    (hiso : ∀ᶠ z : P × P in 𝓝 0, f z.1 = 0 → f z.2 = 0 → π z.1 = π z.2 →
      ∃ g, pull g z.1 = pull 1 z.2)
    (hstab : ∀ γ, ∀ᶠ x in 𝓝 0, f x = 0 → ∀ g,
      pull (g * (σ γ)⁻¹) (τ γ x) = pull g x)
    (hlim : ∀ u v : ℕ → P, Tendsto u atTop (𝓝 0) → Tendsto v atTop (𝓝 0) →
      (∀ i, f (u i) = 0) → (∀ i, f (v i) = 0) → ∀ g : ℕ → A,
      (∀ i, pull (g i) (u i) = pull 1 (v i)) →
      ∃ (φ : ℕ → ℕ) (γ : ℕ → Γ), StrictMono φ ∧
        C.Small (fun m => g (φ m) * (σ (γ m))⁻¹)) :
    ∀ V ∈ 𝓝 (0 : B), ∀ᶠ z : P × P in 𝓝 0,
      f z.1 = 0 → f z.2 = 0 → π z.1 = π z.2 →
        ∃ γ g, g ∈ V ∧ a (g,τ γ z.1) = a (0,z.2) := by
  intro V hV
  by_contra hn
  have hbad : ∃ᶠ z : P × P in 𝓝 0, f z.1 = 0 ∧ f z.2 = 0 ∧
      (∃ g, pull g z.1 = pull 1 z.2) ∧
      ¬ ∃ γ g, g ∈ V ∧ a (g,τ γ z.1) = a (0,z.2) := by
    intro h
    apply hn
    filter_upwards [h,hiso] with z hz h'
    intro hx hy he
    by_contra hno
    exact hz ⟨hx,hy,h' hx hy he,hno⟩
  obtain ⟨z,hz,hbad'⟩ := Filter.exists_seq_forall_of_frequently hbad
  let u (i : ℕ) := (z i).1
  let v (i : ℕ) := (z i).2
  rw [show (0 : P × P) = (0,0) from rfl,nhds_prod_eq] at hz
  have hu : Tendsto u atTop (𝓝 0) := hz.fst
  have hv : Tendsto v atTop (𝓝 0) := hz.snd
  have fu : ∀ i, f (u i) = 0 := fun i => (hbad' i).1
  have fv : ∀ i, f (v i) = 0 := fun i => (hbad' i).2.1
  choose g hg using fun i => (hbad' i).2.2.1
  obtain ⟨φ,γ,hφ,hsmall⟩ := hlim u v hu hv fu fv g hg
  let q (m : ℕ) := g (φ m) * (σ (γ m))⁻¹
  let b (m : ℕ) := T (C.parameter (q m))
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  have hb : Tendsto b atTop (𝓝 0) :=
    ht.comp (C.parameter_tendsto (g := q) hsmall.1 hsmall.2)
  have hu' : Tendsto (u ∘ φ) atTop (𝓝 0) := hu.comp hφ.tendsto_atTop
  have hv' : Tendsto (v ∘ φ) atTop (𝓝 0) := hv.comp hφ.tendsto_atTop
  have hv₀ : Tendsto (fun m => ((0 : B),v (φ m))) atTop (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds hv'
  have hu₀ : Tendsto (fun m => (b m,τ (γ m) (u (φ m)))) atTop (𝓝 0) :=
    hb.prodMk_nhds (tendsto_varying_index τ hτ hu' (fun m => fu _) γ)
  have hs := hu'.eventually (Filter.eventually_all.mpr hstab)
  obtain ⟨m,hV',hq,hs',h₁,h₂⟩ :=
    ((hb.eventually hV).and (hsmall.1.and (hs.and
      ((hu₀.eventually ha).and (hv₀.eventually ha))))).exists
  apply (hbad' (φ m)).2.2.2
  refine ⟨γ m,b m,hV',?_⟩
  have he : T (C.parameter 1) = 0 := by rw [C.parameter_one,map_zero]
  exact (h₁ (q m) hq rfl).trans
    ((hs' (γ m) (fu _) (g (φ m))).trans ((hg (φ m)).trans (h₂ 1 C.unit he).symm))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
