import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicGaugeJets

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

variable {A α : Type*} [Group A] [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} {n : ℕ}

/-- On its domain the chart records the scalar components of the displacements
of a bundle automorphism and their actual spatial derivatives. -/
structure GaugeCoordinates (A : Type*) [Group A] {α : Type*} [Fintype α] {W : α → Set ℂ}
    (μ : ∀ a, Measure (W a)) (n : ℕ) where
  dom : Set A
  coord : A → α → ℂ → ℂ
  jets : A → JetSpace μ n
  unit : (1 : A) ∈ dom
  centered : ∀ a, ∀ z ∈ W a, ∀ᶠ x in 𝓝 z, coord 1 a x = 0
  continuous : ∀ g ∈ dom, ∀ a, ContinuousOn (coord g a) (W a)
  faithful : ∀ g ∈ dom, ∀ h ∈ dom, (∀ a, ∀ z ∈ W a, coord g a z = coord h a z) → g = h
  rows : ∀ g ∈ dom, ∀ a (r : Index n), ∀ᵐ z : W a ∂μ a,
    jets g a r z = spatial (dirs r) (coord g a) z.val

namespace GaugeCoordinates
variable (C : GaugeCoordinates A μ n)

/-- The Sobolev parameter space is the closed linear span of the smooth
displacement arrays. -/
def model : Submodule ℂ (JetSpace μ n) :=
  (Submodule.span ℂ (C.jets '' C.dom)).topologicalClosure

instance model_complete : CompleteSpace C.model :=
  (show IsClosed (C.model : Set (JetSpace μ n)) from isClosed_closure).completeSpace_coe

theorem jet_unit : C.jets 1 = 0 := by
  ext a r
  filter_upwards [C.rows 1 C.unit a r,Lp.coeFn_zero ℂ 2 (μ a)] with z hz hzero
  have he : C.coord 1 a =ᶠ[𝓝 z.val] fun _ => 0 := C.centered a z.val z.property
  exact hz.trans ((spatial_congr he _).trans ((spatial_zero _).trans hzero.symm))

def parameter (g : A) : C.model := by
  classical
  exact if hg : g ∈ C.dom then
    ⟨C.jets g,subset_closure (Submodule.subset_span (mem_image_of_mem _ hg))⟩ else 0

theorem parameter_coe {g : A} (hg : g ∈ C.dom) :
    (C.parameter g : JetSpace μ n) = C.jets g := by
  simp [parameter,hg]

theorem parameter_one : C.parameter 1 = 0 := by
  apply Subtype.ext
  exact (C.parameter_coe C.unit).trans C.jet_unit

theorem parameter_inj [∀ a, Measure.IsOpenPosMeasure (μ a)] :
    Set.InjOn C.parameter C.dom := by
  intro g hg h hh heq
  have he : C.jets g = C.jets h := by
    rw [← C.parameter_coe hg,← C.parameter_coe hh,heq]
  refine C.faithful g hg h hh ?_
  intro a z hz
  let r : Index n := ⟨0,fun _ => false⟩
  have hm : (fun x : W a => C.coord g a x.val) =ᵐ[μ a] fun x => C.coord h a x.val := by
    filter_upwards [C.rows g hg a r,C.rows h hh a r] with y hy hy'
    rw [he] at hy
    exact hy.symm.trans hy'
  have hv := Measure.eq_of_ae_eq hm (C.continuous g hg a).domRestrict
    (C.continuous h hh a).domRestrict
  exact congrFun hv ⟨z,hz⟩

theorem parameter_tendsto [∀ a, IsFiniteMeasure (μ a)] {ι : Type*} {l : Filter ι}
    {g : ι → A} (hg : ∀ᶠ m in l, g m ∈ C.dom)
    (hsmall : ∀ a (r : Index n), TendstoUniformlyOn
      (fun m => spatial (dirs r) (C.coord (g m) a)) (fun _ => 0) l (W a)) :
    Tendsto (fun m => C.parameter (g m)) l (𝓝 0) := by
  have ht := jet_limit (R := fun m => C.jets (g m)) (u := fun m => C.coord (g m))
    (fun a r => hg.mono fun m hm => C.rows (g m) hm a r) hsmall
  rw [tendsto_subtype_rng]
  exact ht.congr' (hg.mono fun m hm => (C.parameter_coe hm).symm)

end GaugeCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
