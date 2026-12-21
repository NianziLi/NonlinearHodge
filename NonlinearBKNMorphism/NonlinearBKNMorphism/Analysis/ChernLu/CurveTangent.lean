import NonlinearBKNMorphism.Analysis.ChernLu.GaussianCurve
import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionForm
import NonlinearBKNMorphism.Cohomology.Sections.ChernChart

/-!
# Tangent line of a compact complex curve

Use the coordinate frames obtained by making the coordinate vector
unitary at the centre of each chart. Their transition functions are
the local Jacobians in these rescaled coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Bochner Coupling.Global Subfibrations
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)

local instance complexAtlas : IsManifold 𝓘(ℂ,B) ∞ S := complexAtlasSmooth B S
local instance realAtlas : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realFinite : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "c" => chartAt B

theorem chart_back (i s : S) (h : s ∈ (c i).source) (v : B) :
    chartD i s (backD i (c i s) v) = v := by
  let G := chartD (B := B) i s
  let F := backD i (c i s)
  have he : Function.LeftInverse F G := backD_chart i s h
  have hs := (LinearMap.injective_iff_surjective (f := G.toLinearMap)).mp he.injective
  obtain ⟨u,rfl⟩ := hs v
  exact congrArg G (he u)

variable [Unique (Index B)]

def frame (i s : S) : B := backD i (c i s) (unitaryFrame Ω hΩ i default)

theorem frame_ne (i s : S) (h : s ∈ (c i).source) : frame Ω hΩ i s ≠ 0 := by
  intro he
  have h₀ := congrArg (chartD i s) he
  rw [frame,chart_back i s h,map_zero] at h₀
  exact (unitaryFrame Ω hΩ i).ne_zero _ h₀

def coeff (i : S) : B →L[ℂ] ℂ := (innerSL ℂ (axes B default)).comp
    (unitary Ω hΩ i).toContinuousLinearMap

theorem coeff_mul (i : S) (v : B) : coeff Ω hΩ i v • unitaryFrame Ω hΩ i default = v := by
  apply (unitary Ω hΩ i).injective
  rw [map_smul,unitary_axis]
  have h := (axes B).sum_repr (unitary Ω hΩ i v)
  rw [Fintype.sum_unique,OrthonormalBasis.repr_apply_apply] at h
  exact h

def change (i j s : S) : ℂ :=
  coeff Ω hΩ i (fderiv ℂ ((c i) ∘ (c j).symm) (c j s) (unitaryFrame Ω hΩ j default))

theorem change_frame (i j s : S) (hi : s ∈ (c i).source) (hj : s ∈ (c j).source) :
    change Ω hΩ i j s • frame Ω hΩ i s = frame Ω hΩ j s := by
  have h : fderiv ℂ ((c i) ∘ (c j).symm) (c j s) =
      (chartD i s).comp (backD j (c j s)) := by
    have e := mfderiv_comp (c j s)
      (show MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (c i) ((c j).symm (c j s)) from
        chart_hol i (by rwa [(c j).left_inv hj])) (symm_hol j ((c j).map_source hj))
    rw [mfderiv_eq_fderiv] at e
    refine e.trans ?_
    change (chartD i ((c j).symm (c j s))).comp (backD j (c j s)) = _
    rw [(c j).left_inv hj]
  rw [change, h, frame, ← map_smul, coeff_mul, ContinuousLinearMap.comp_apply,
      backD_chart i s hi]
  rfl

theorem change_regular (i j s : S) (hi : s ∈ (c i).source) (hj : s ∈ (c j).source) :
    Line.Regular (B := B) (change Ω hΩ i j) s := by
  have hg : ∀ᶠ t in 𝓝 s, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) (change Ω hΩ i j) t := by
    filter_upwards [(c i).open_source.eventually_mem hi,(c j).open_source.eventually_mem hj]
      with t ht hu
    have hc := (contMDiffOn_chart (I := 𝓘(ℂ,B)) (n := ∞) (x := i)).contMDiffAt
      ((c i).open_source.mem_nhds ht)
    have hd := (contMDiffOn_chart_symm (I := 𝓘(ℂ,B)) (n := ∞) (x := j)).contMDiffAt
      ((c j).open_target.mem_nhds ((c j).map_source hu))
    have he : ContDiffAt ℂ ∞ ((c i) ∘ (c j).symm) (c j t) := by
      have ha : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) ∞ (c i) ((c j).symm (c j t)) := by
        rw [(c j).left_inv hu]
        exact hc
      exact (ha.comp _ hd).contDiffAt
    have hh : ContDiffAt ℂ ∞
        (fun y => coeff Ω hΩ i (fderiv ℂ ((c i) ∘ (c j).symm) y
          (unitaryFrame Ω hΩ j default))) (c j t) :=
      (coeff Ω hΩ i).contDiff.contDiffAt.comp _
        ((he.fderiv_right (by simp)).clm_apply contDiffAt_const)
    exact (mdifferentiableAt_iff_differentiableAt.mpr
      (hh.differentiableAt (by simp))).comp t (chart_hol j hu)
  have hr := smooth_of_germ hg
  exact ⟨hr,fun v => complexJ_mfderiv hg.self_of_nhds (hr.mdifferentiableAt (by simp)) v⟩

def weight (i s : S) := ‖unitary Ω hΩ s (frame Ω hΩ i s)‖ ^ 2

theorem weight_smooth (i s : S) (hi : s ∈ (c i).source) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ (weight Ω hΩ i) s := by
  let e := unitaryFrame Ω hΩ i default
  have hp := (regularity_plot hΩ.1 (c i).open_target
    (p := (c i).symm) contMDiffOn_chart_symm).1
  have ha := hp.contDiffAt ((c i).open_target.mem_nhds ((c i).map_source hi))
  have hv := (ContinuousAlternatingMap.apply ℝ B ℝ ![e,I • e]).contDiff.contDiffAt.comp _ ha
  have hc := (contMDiffOn_chart (I := 𝓘(ℝ,B)) (n := ∞) (x := i)).contMDiffAt
    ((c i).open_source.mem_nhds hi)
  apply ((contMDiffAt_iff_contDiffAt.mpr hv).comp s hc).congr_of_eventuallyEq
  filter_upwards [(c i).open_source.eventually_mem hi] with t ht
  rw [weight, unitary_norm]
  change _ = val Ω ((c i).symm (c i t)) (D B B (c i).symm (c i t) ∘ ![e,I • e])
  rw [(c i).left_inv ht]
  congr 1
  funext k
  fin_cases k <;> simp only [Function.comp_apply,backD_real i _ ((c i).map_source ht)]
  · rfl
  · exact (map_smul (backD i (c i t)) I e).symm

/-- The holomorphic tangent line with its original Hermitian metric. -/
def tangent : Line.Atlas B S where
  U i := (c i).source
  opened i := (c i).open_source
  center i := mem_chart_source B i
  g := change Ω hΩ
  reg := change_regular Ω hΩ
  diag i s hi := by
    apply smul_left_injective ℂ (frame_ne Ω hΩ i s hi)
    dsimp only
    rw [one_smul,change_frame Ω hΩ i i s hi hi]
  cocycle i j k s hi hj hk := by
    apply smul_left_injective ℂ (frame_ne Ω hΩ i s hi)
    dsimp only
    rw [mul_comm,mul_smul,change_frame Ω hΩ i j s hi hj,
      change_frame Ω hΩ j k s hj hk,change_frame Ω hΩ i k s hi hk]
  h := weight Ω hΩ
  pos i s hi := by
    have hn := (unitary Ω hΩ s).map_ne_zero_iff.mpr (frame_ne Ω hΩ i s hi)
    exact pow_pos (norm_pos_iff.mpr hn) _
  smooth := weight_smooth Ω hΩ
  metric i j s hi hj := by
    rw [weight,← change_frame Ω hΩ i j s hi hj, map_smul,norm_smul,mul_pow,mul_comm]
    rfl

end NonlinearBKNMorphism.ChernLu.Normal.Curve
