import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Hermitian forms on complex manifolds

Choose a constant positive form on the model. Pulling it back by the
preferred complex charts and taking a locally finite weighted sum gives
a smooth Hermitian form. In complex dimension one the penultimate power
is automatically closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set Coupling.Global
open scoped Manifold Topology ContDiff

namespace HermitianConstruction

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]

local instance existenceDimReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

private def plane : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (Complex.reCLM.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.imCLM))

private theorem plane_apply (z w : ℂ) :
    plane ![z,w] = z.re * w.im - w.re * z.im := by
  rw [plane, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  change ((-1 : ℤ)^0) • (z.re * w.im) + ((-1 : ℤ)^1) • (w.re * z.im) = _
  simp [sub_eq_add_neg]

variable {n : ℕ} (b : Module.Basis (Fin n) ℂ B)

def model : Coupling.TwoForm B :=
  ∑ i, plane.compContinuousLinearMap ((b.coord i).toContinuousLinearMap.restrictScalars ℝ)

private theorem model_eval (v w : B) :
    model b ![v,w] = ∑ i, (((b.coord i) v).re * ((b.coord i) w).im -
      ((b.coord i) w).re * ((b.coord i) v).im) := by
  rw [model, ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← plane_apply]
  change plane (fun k => b.coord i (![v,w] k)) = _
  congr 1
  funext k
  fin_cases k <;> rfl

theorem model_I (v w : B) :
    model b ![Complex.I • v, Complex.I • w] = model b ![v,w] := by
  rw [model_eval, model_eval]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem model_pos (v : B) (hv : v ≠ 0) : 0 < model b ![v, Complex.I • v] := by
  have e : model b ![v, Complex.I • v] = ∑ i, Complex.normSq (b.coord i v) := by
    rw [model_eval]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  rw [e]
  have h : ∃ i, b.coord i v ≠ 0 := by
    by_contra! hn
    exact hv (b.ext_elem fun i => by simpa only [Module.Basis.coord_apply, map_zero, Finsupp.zero_apply] using hn i)
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace B S]

variable (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S univ)

def patched : Subfibrations.TwoForm B S :=
  fun s => ∑ᶠ i, ρ i s • (model b).compContinuousLinearMap (D B B (chartAt B i) s)

/-- Over a neighbourhood of a point only the charts through that point occur. -/
private theorem local_formula (s : S) : ∀ᶠ t in 𝓝 s, ∀ v : Fin 2 → B,
    val (patched b ρ) t v = ∑ i ∈ ρ.fintsupport s, ρ i t *
      model b (fun j => D B B (chartAt B i) t (v j)) := by
  filter_upwards [ρ.eventually_fintsupport_subset s] with t ht
  intro v
  change (∑ᶠ i, ρ i t • (model b).compContinuousLinearMap (D B B (chartAt B i) t)) v = _
  rw [finsum_eq_sum_of_support_subset _ (s := ρ.fintsupport s), ContinuousAlternatingMap.sum_apply]
  · rfl
  · intro i hi
    apply ht
    rw [ρ.mem_fintsupport_iff]
    refine subset_tsupport _ ?_
    intro hn
    apply hi
    change ρ i t = 0 at hn
    simp only [hn, zero_smul]

private theorem local_pair (s : S) (v w : B) :
    val (patched b ρ) s ![v,w] = ∑ i ∈ ρ.fintsupport s, ρ i s *
      model b ![D B B (chartAt B i) s v, D B B (chartAt B i) s w] := by
  rw [(local_formula b ρ s).self_of_nhds]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  fin_cases j <;> rfl

variable (sub : ρ.IsSubordinate fun i => (chartAt B i).source)

include sub

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
private theorem active (s i : S) (hi : i ∈ ρ.fintsupport s) :
    s ∈ (chartAt B i).source :=
  sub i ((ρ.mem_fintsupport_iff s i).1 hi)

variable [IsManifold 𝓘(ℂ,B) 1 S]
local instance existenceBaseReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

theorem smooth : Subfibrations.SmoothTwo (patched b ρ) := by
  intro m p U ho hp x hx
  have hp' := hp.contMDiffAt (ho.mem_nhds hx)
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_exterior_eval
  intro v
  let E := Fin m → ℝ
  let F := fun i y => ρ i (p y) * model b
    (fun j => D B B (chartAt B i) (p y) (D E B p y (v j)))
  have hs : ContDiffAt ℝ ∞ (fun y => ∑ i ∈ ρ.fintsupport (p x), F i y) x := by
    apply ContDiffAt.sum
    intro i hi
    let c := chartAt B i
    have hf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c c.source := contMDiffOn_chart
    have hn := c.open_source.mem_nhds (active ρ sub (p x) i hi)
    have hq : ContDiffAt ℝ ∞ (c ∘ p) x :=
      contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt hn).comp x hp')
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ (c ∘ p)) x := hq.fderiv_right (by simp)
    have he : ContDiffAt ℝ ∞ (fun y => model b (fun j => fderiv ℝ (c ∘ p) y (v j))) x := by
      exact (model b).toContinuousMultilinearMap.contDiff.contDiffAt.comp x
        (contDiffAt_pi.mpr fun j => hd.clm_apply contDiffAt_const)
    have hw : ContDiffAt ℝ ∞ (fun y => ρ i (p y)) x :=
      contMDiffAt_iff_contDiffAt.mp (((ρ i).contMDiff (p x)).comp x hp')
    apply (hw.mul he).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx, hp'.continuousAt.preimage_mem_nhds hn] with y hy hcy
    have k := (hf.contMDiffAt (c.open_source.mem_nhds hcy)).mdifferentiableAt (by simp)
    have l := (hp.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
    have e : D E B (c ∘ p) y = (D B B c (p y)).comp (D E B p y) := mfderiv_comp y k l
    have d : D E B (c ∘ p) y = fderiv ℝ (c ∘ p) y := mfderiv_eq_fderiv
    rw [← d, e]
    rfl
  apply hs.congr_of_eventuallyEq
  filter_upwards [hp'.continuousAt.eventually (local_formula b ρ (p x))] with y hy
  exact hy (fun j => D E B p y (v j))

theorem type_eleven :
    Subfibrations.TypeEleven (baseComplex B S) (patched b ρ) := by
  intro x
  change ∀ v w : B, val (patched b ρ) x ![Complex.I • v, Complex.I • w] =
    val (patched b ρ) x ![v,w]
  intro v w
  rw [local_pair, local_pair]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := FiberBlocks.chartAt_deriv_I i x (active ρ sub x i hi)
  rw [e, e, model_I]

theorem positive (s : S) (v : B) (hv : v ≠ 0) :
    0 < val (patched b ρ) s ![v,Complex.I • v] := by
  rw [local_pair]
  have pos (i : S) (hi : i ∈ ρ.fintsupport s) :
      0 < model b ![D B B (chartAt B i) s v, D B B (chartAt B i) s (Complex.I • v)] := by
    have hc := active ρ sub s i hi
    rw [FiberBlocks.chartAt_deriv_I i s hc]
    apply model_pos
    intro h
    have e : MetricTensor.chartInverse (chartAt B i) s (D B B (chartAt B i) s v) = v :=
      MetricTensor.chartInverse_forward _ contMDiffOn_chart contMDiffOn_chart_symm s hc v
    rw [h, map_zero] at e
    exact hv e.symm
  obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ s)
  have hm := (ρ.mem_fintsupport_iff s i).mpr (subset_tsupport _ hi.ne')
  exact Finset.sum_pos' (fun j hj => mul_nonneg (ρ.nonneg j s) (pos j hj).le)
    ⟨i,hm,mul_pos hi (pos i hm)⟩

theorem hermitian : Subfibrations.Hermitian (baseComplex B S) (patched b ρ) :=
  ⟨smooth b ρ sub, type_eleven b ρ sub, fun z hz => positive b ρ sub z.1 z.2 hz⟩

end HermitianConstruction

variable (B S : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SigmaCompactSpace S]

/-- Every Hausdorff σ-compact finite-dimensional complex manifold
admits a smooth positive real (1,1)-form. -/
theorem exists_hermitian : ∃ Ω, Subfibrations.Hermitian (baseComplex B S) Ω := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  let _ : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,B) S
  exact ⟨_, HermitianConstruction.hermitian (Module.finBasis ℂ B) ρ sub⟩

/-- A curve admits a semi-Kähler metric without any hypothesis on a total space. -/
theorem exists_curve_semiKahler (h : Module.finrank ℂ B ≤ 1) :
    ∃ Ω, Subfibrations.Hermitian (baseComplex B S) Ω ∧
      ClosedPowerOn Ω (Module.finrank ℂ B - 1) := by
  rw [Nat.sub_eq_zero_of_le h]
  obtain ⟨Ω, hΩ⟩ := exists_hermitian B S
  exact ⟨Ω,hΩ,closedPowerOn_zero Ω⟩

end NonlinearBKNMorphism.Bochner

