import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPotentialApproximation
import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialClassKernel

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous

set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

private def mass (Ω : Forms n Y) (c : Patch n Y) : Measure Y :=
  Measure.map c.param (((chartLebesgue n).restrict c.dom).withDensity
    (fun z => ENNReal.ofReal (symplecticDensity (Ω c z))))

private lemma param_meas (c : Patch n Y) : Measurable c.param := by
  let p : Coord n → RealCoord n := fun z j => if j.2 then (z j.1).im else (z j.1).re
  have hm : Continuous p := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact Complex.continuous_re.comp (continuous_apply i)
    · exact Complex.continuous_im.comp (continuous_apply i)
  have he : (c.param ∘ complexify) ∘ p = c.param := by
    funext z
    apply congrArg c.param
    funext i
    exact Complex.re_add_im (z i)
  rw [← he]
  exact c.meas.comp hm.measurable

variable [BorelSpace Y]

private lemma push_mono (e : Y ≃ₜ Y) {μ ν : Measure Y} (h : μ ≤ ν) :
    Measure.map e μ ≤ Measure.map e ν := by
  refine Measure.le_iff.mpr ?_
  intro S hS
  rw [Measure.map_apply e.continuous.measurable hS,Measure.map_apply e.continuous.measurable hS]
  exact h _

private lemma push_cancel (e : Y ≃ₜ Y) (μ : Measure Y) :
    Measure.map e.symm (Measure.map e μ) = μ := by
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id]

private lemma push_mass (f : Bihol n Y) (Ω : Forms n Y) (c : Patch n Y) :
    Measure.map f.e (mass (pull f Ω) c) = mass Ω (move f c) := by
  unfold mass
  rw [Measure.map_map f.e.continuous.measurable (param_meas c)]
  rfl

/-- Pulling back the form pulls back its volume without any assumption
that the automorphism preserve the individual components. -/
theorem map_kahlerVolume (f : Bihol n Y) (Ω : Forms n Y) :
    Measure.map f.e (kahlerVolume (pull f Ω)) = kahlerVolume Ω := by
  change Measure.map f.e (sSup (range (mass (pull f Ω)))) = sSup (range (mass Ω))
  have hle : sSup (range (mass (pull f Ω))) ≤ Measure.map f.e.symm (sSup (range (mass Ω))) := by
    refine sSup_le ?_
    rintro _ ⟨c,rfl⟩
    have h := push_mono f.e.symm (show mass Ω (move f c) ≤ sSup (range (mass Ω)) from
      le_sSup ⟨_,rfl⟩)
    rw [← push_mass f Ω c,push_cancel] at h
    exact h
  refine le_antisymm ((push_mono f.e hle).trans (push_cancel f.e.symm _).le) (sSup_le ?_)
  rintro _ ⟨c,rfl⟩
  let k : Bihol n Y := ⟨f.e.symm,f.invHol,f.hol⟩
  have h := push_mono f.e (show mass (pull f Ω) (move k c) ≤ sSup (range (mass (pull f Ω)))
    from le_sSup ⟨_,rfl⟩)
  have he : move f (move k c) = c := by
    refine Patch.ext rfl ?_
    funext z
    exact f.e.apply_symm_apply (c.param z)
  rw [push_mass,he] at h
  exact h

/-- Component means transform with the corresponding component. -/
theorem integral_component_pull (f : Bihol n Y) (Ω : Forms n Y) (u : Y → ℝ)
    (hu : Continuous u) (x : Y) :
    (∫ y in connectedComponent x, u (f.e y) ∂kahlerVolume (pull f Ω)) =
      ∫ y in connectedComponent (f.e x), u y ∂kahlerVolume Ω := by
  have hmem : f.e ⁻¹' connectedComponent (f.e x) = connectedComponent x := by
    have h (e : Y ≃ₜ Y) {x y : Y} (hy : y ∈ connectedComponent x) :
        e y ∈ connectedComponent (e x) :=
      (isPreconnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
        ⟨x,mem_connectedComponent,rfl⟩ ⟨y,hy,rfl⟩
    ext y
    change f.e y ∈ connectedComponent (f.e x) ↔ y ∈ connectedComponent x
    exact ⟨fun hy => by simpa using h f.e.symm hy,fun hy => h f.e hy⟩
  rw [← map_kahlerVolume f Ω,
    setIntegral_map isClosed_connectedComponent.measurableSet hu.aestronglyMeasurable
      f.e.continuous.measurable.aemeasurable,hmem]

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Componentwise normalization removes the kernel of ddᶜ even on a
disconnected compact Kähler manifold. -/
theorem smoothFunctions_unique {Ω : Forms n Y} (hΩ : Kahler Ω)
    (u v : smoothFunctions n Y)
    (hu : ∀ x, (∫ y in connectedComponent x, u.val y ∂kahlerVolume Ω) = 0)
    (hv : ∀ x, (∫ y in connectedComponent x, v.val y ∂kahlerVolume Ω) = 0)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, ddc u.val c z a b = ddc v.val c z a b) :
    u = v := by
  have hm : ddCMap u = ddCMap v := by
    funext c z a b
    exact he c z z.property a b
  have hd : ddCMap (u - v) = 0 := by rw [map_sub,hm,sub_self]
  have hh : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, 2 * ddc (u-v).val c z a b = 0 := by
    intro c z hz a b
    change 2 * ddCMap (u - v) c ⟨z,hz⟩ a b = 0
    rw [hd]
    exact mul_zero _
  have hc := (ClassGeometry.kernelFromKahler Ω hΩ (u-v).val (u-v).property).1.mp hh
  have h1 : IsManifold 𝓘(ℂ, Coord n) 1 Y := inferInstance
  let : IsFiniteMeasure (kahlerVolume Ω) := volume_finite hΩ
  apply Subtype.ext
  funext x
  have hx : connectedComponent x ∈ 𝓝 x := by
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) x
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
    have him : IsPreconnected (c.param '' Metric.ball z r) :=
      (convex_ball z r).isPreconnected.image c.param fun w hw =>
        (c.hol w (hs hw)).continuousAt.continuousWithinAt
    exact mem_of_superset (param_nhds c hz (Metric.ball_mem_nhds z hr))
      (him.subset_connectedComponent ⟨z,Metric.mem_ball_self hr,rfl⟩)
  have hp := volume_pos hΩ isClosed_connectedComponent.measurableSet hx
  have hm0 : (kahlerVolume Ω).real (connectedComponent x) ≠ 0 :=
    (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
  have hi : (∫ y in connectedComponent x, (u-v).val y ∂kahlerVolume Ω) = 0 := by
    change (∫ y in connectedComponent x, u.val y - v.val y ∂kahlerVolume Ω) = 0
    rw [integral_sub (u.property.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      (v.property.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn,
      hu,hv,sub_self]
  have hconst : (∫ y in connectedComponent x, (u-v).val y ∂kahlerVolume Ω) =
      (∫ _y in connectedComponent x, (u-v).val x ∂kahlerVolume Ω) :=
    setIntegral_congr_fun isClosed_connectedComponent.measurableSet (hc x)
  rw [hconst,setIntegral_const,smul_eq_mul] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hm0)

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
