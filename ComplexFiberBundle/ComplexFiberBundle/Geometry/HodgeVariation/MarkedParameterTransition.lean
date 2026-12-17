import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingFamilyVariation
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S B κ α : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {T : Parameter}
    {N : ComplexBase B} {c : B → α → OpenPartialHomeomorph S ℂ} {p : T.Pts → B}

/-- The smooth marking identifies each relative curve chart with a
smooth coordinate on the product of the marked surface and the base.
All derivatives here are on the original base, before parameter pullback. -/
structure MarkedCoordinates (N : ComplexBase B) (D : Charts S (Fin 2 → ℝ) κ)
    (c : B → α → OpenPartialHomeomorph S ℂ) : Prop where
  hol : RelativeCoordinates (X := fun _ => S) N c
  op : ∀ i, IsOpen {p : B × S | p.2 ∈ (c p.1 i).source}
  cont : ∀ i (p : B × S), p.2 ∈ (c p.1 i).source →
    ContinuousAt (fun q : B × S => c q.1 i q.2) p
  smooth : ∀ b i j x, x ∈ (c b i).source → x ∈ (D.c j).source →
    ContDiffAt ℝ ∞ (fun z : Coord (N.dim b) × (Fin 2 → ℝ) =>
      c ((N.c b).symm z.1) i ((D.c j).symm z.2)) (N.c b b,D.c j x)
  inverse : ∀ b i z, z ∈ (c b i).target →
    Into D (fun q : Coord (N.dim b) × ℂ => (c ((N.c b).symm q.1) i).symm q.2)
      (N.c b b,z)

variable (hT : IsOpen T.region) (h : MarkedCoordinates N D c) (hp : N.plots T p)

include hp hT in
theorem base_differentiable (t₀ t : T.Pts) :
    DifferentiableAt ℂ (fun z => N.c (p t) (p (ret t₀ z))) t.val := by
  obtain ⟨g,hg,he⟩ := hp.2 t (p t) (N.mem _)
  apply hg.self_of_nhds.congr_of_eventuallyEq
  have hr := ret_cont hT t₀ t.property
  have hs : ∀ᶠ z in 𝓝 t.val, g (ret t₀ z).val = N.c (p t) (p (ret t₀ z)) :=
    hr.eventually (by rwa [ret_val])
  filter_upwards [hs,hT.eventually_mem t.property] with z hz hz'
  rw [val_ret t₀ hz'] at hz
  exact hz.symm

include hp hT in
theorem base_smooth (t₀ t : T.Pts) :
    ContDiffAt ℝ ∞ (fun z => N.c (p t) (p (ret t₀ z))) t.val := by
  obtain ⟨g,hg,he⟩ := hp.2 t (p t) (N.mem _)
  have hs : ContDiffAt ℝ ∞ g t.val :=
    NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt hg
  apply hs.congr_of_eventuallyEq
  have hr := ret_cont hT t₀ t.property
  have hs' : ∀ᶠ z in 𝓝 t.val, g (ret t₀ z).val = N.c (p t) (p (ret t₀ z)) :=
    hr.eventually (by rwa [ret_val])
  filter_upwards [hs',hT.eventually_mem t.property] with z hz hz'
  rw [val_ret t₀ hz'] at hz
  exact hz.symm

include hp hT in
theorem base_inverse_near (t₀ t : T.Pts) :
    ∀ᶠ z in 𝓝 t.val,
      (N.c (p t)).symm (N.c (p t) (p (ret t₀ z))) = p (ret t₀ z) := by
  have ht : p (ret t₀ t.val) ∈ (N.c (p t)).source := by rw [ret_val]; exact N.mem _
  have hd : ContinuousAt (fun z => p (ret t₀ z)) t.val :=
    hp.1.continuousAt.comp (ret_cont hT t₀ t.property)
  exact (hd.eventually ((N.c (p t)).open_source.eventually_mem ht)).mono
    fun _ hz => (N.c (p t)).left_inv hz

include hp hT h in
theorem MarkedCoordinates.curve_hol :
    CurveHol T (fun t => c (p t)) := by
  intro t₀ t i j x hi hj
  let b := p t
  let a := fun q : Coord T.dim × ℂ => (N.c b (p (ret t₀ q.1)),q.2)
  let z := (t.val,c b i x)
  have ha : DifferentiableAt ℂ a z :=
    ((base_differentiable hT hp t₀ t).comp (f := Prod.fst) z differentiableAt_fst).prodMk
      differentiableAt_snd
  have he : (a z).1 = N.c b b := by simp [a,z,ret_val,b]
  have hb : (N.c b).symm (a z).1 = b := he.symm ▸ (N.c b).left_inv (N.mem b)
  have h₁ : (a z).1 ∈ (N.c b).target := he.symm ▸ (N.c b).map_source (N.mem b)
  have h₂ : (a z).2 ∈ (c ((N.c b).symm (a z).1) i).target := by
    rw [hb]
    exact (c b i).map_source hi
  have h₃ : (c ((N.c b).symm (a z).1) i).symm (a z).2 ∈ (c ((N.c b).symm (a z).1) j).source := by
    rw [hb]
    change (c b i).symm (c b i x) ∈ _
    rwa [(c b i).left_inv hi]
  apply ((h.hol.2.2.2 b i j (a z) h₁ h₂ h₃).comp z ha).congr_of_eventuallyEq
  have hf : ContinuousAt Prod.fst z := continuousAt_fst
  filter_upwards [hf.eventually (base_inverse_near hT hp t₀ t)] with q hq
  exact congrArg (fun u => c u j ((c u i).symm q.2)) hq.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
