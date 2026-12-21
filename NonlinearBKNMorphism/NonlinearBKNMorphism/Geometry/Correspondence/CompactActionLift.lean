import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothFrameLifts
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Recovering a compact group parameter from its orbits

For a faithful smooth action of a compact Lie group, pointwise continuity
of the action recovers continuity of the parameter. Finitely many orbit
coordinates give a smooth local left inverse near the identity, so
differentiability and smoothness can also be tested orbit by orbit.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Filter Global Graphs.Suspension.PathCover.SmoothFrameLifts
open scoped Manifold Topology ContDiff

variable {H E Y V : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E H]
    [LieGroup 𝓘(ℝ,E) ∞ H]
    [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ,V) ∞ Y]
    [MulAction H Y] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ H Y]

local notation "IH" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,V)

variable {S B : Type*} [TopologicalSpace S] {k : S → H} {s : S}

omit [IsManifold IY ∞ Y] in
include E V in
theorem continuousAt_of_inverse_orbits [CompactSpace H] [T2Space Y]
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (h : ∀ y : Y, ContinuousAt (fun t => (k t)⁻¹ • y) s) :
    ContinuousAt k s := by
  let F := fun (a : H) (y : Y) => a⁻¹ • y
  have hc : Continuous F := continuous_pi fun y =>
    (smooth_inverse_orbit (K := H) (L := E) (E := V) y).continuous
  have hi : Function.Injective F :=
    fun a b h => inv_injective (faithful _ _ (congrFun h))
  exact (hc.isClosedEmbedding hi).isEmbedding.isInducing.continuousAt_iff.mpr
    (continuousAt_pi.mpr h)

private def orbitSample (t : Finset Y) (h : H) (i : t) : V :=
  chartAt V i.val (h⁻¹ • i.val)

private theorem orbitSample_smooth (t : Finset Y) :
    ContMDiffAt IH 𝓘(ℝ,t → V) ∞ (orbitSample (H := H) (V := V) t) 1 := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  have hc : ContMDiffAt IY IY ∞ (chartAt V i.val) ((1 : H)⁻¹ • i.val) := by
    rw [inv_one,one_smul]
    exact (contMDiffOn_chart (I := IY) (n := ∞) (x := i.val)).contMDiffAt
      ((chartAt V i.val).open_source.mem_nhds (mem_chart_source _ _))
  exact hc.comp 1 (smooth_inverse_orbit (K := H) (L := E) (E := V) i.val 1)

private theorem orbitSample_deriv (t : Finset Y) (a : E) (i : t) :
    D E (t → V) (orbitSample (H := H) (V := V) t) 1 a i = fundamental H E V i.val a := by
  let P : (t → V) →L[ℝ] V := ContinuousLinearMap.proj i
  let u := orbitSample (H := H) (V := V) t
  let m := fun h : H => h⁻¹ • i.val
  let e := chartAt V i.val
  have h₀ : m 1 = i.val := by simp [m]
  have hc : MDifferentiableAt IY IY e (m 1) := by
    rw [h₀]
    exact (mdifferentiable_chart i.val).mdifferentiableAt (mem_chart_source _ _)
  have hs := (orbitSample_smooth (H := H) (E := E) (V := V) t).mdifferentiableAt (by simp)
  have hp := mfderiv_comp (1 : H) (f := u) (g := P)
    (P.differentiableAt.mdifferentiableAt (x := u 1)) hs
  have he : P ∘ u = e ∘ m := rfl
  have hm : MDifferentiableAt IH IY m 1 :=
    (smooth_inverse_orbit (K := H) (L := E) (E := V) i.val 1).mdifferentiableAt (by simp)
  rw [he,mfderiv_comp 1 hc hm,mfderiv_eq_fderiv,P.fderiv] at hp
  have hid (b : V) : D V V e (m 1) b = b := by
    rw [h₀]
    exact (DFunLike.congr_fun
      (mfderiv_chartAt_eq_tangentCoordChange (I := IY) (mem_chart_source V i.val)) b).trans
        (tangentCoordChange_self (I := IY) (mem_extChartAt_source i.val))
  exact (DFunLike.congr_fun hp.symm a).trans (hid _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Finitely many orbit coordinates provide a smooth local inverse.
This uses faithfulness alone, with no compactness assumption. -/
theorem orbit_local_inverse (faithful : ∀ h k : H, (∀ y : Y, h • y = k • y) → h = k) :
    ∃ (t : Finset Y) (g : (t → V) → H),
      ContMDiffAt 𝓘(ℝ,t → V) IH ∞ g (fun i => chartAt V i.val i.val) ∧
      ∀ᶠ h : H in 𝓝 1, g (fun i => chartAt V i.val (h⁻¹ • i.val)) = h := by
  let T := HamiltonianAction.action H E Y V
  obtain ⟨t,R,hR⟩ := reconstruct T
  let u := orbitSample (H := H) (V := V) t
  have hd : Function.Injective (D E (t → V) u 1) := by
    intro a b hab
    have eq (a : E) : a = R (D E (t → V) u 1 a) := by
      have he : D E (t → V) u 1 a = fun i => T a i.val := funext (orbitSample_deriv (H := H) (V := V) t a)
      rw [he]
      exact fundamental_injective (E := E) (V := V) faithful (hR (T a) ⟨a,rfl⟩)
    exact (eq a).trans ((congrArg R hab).trans (eq b).symm)
  obtain ⟨g,hg,hgu⟩ := Graphs.Immersed.leftInverse (orbitSample_smooth t) hd
  refine ⟨t,g,?_,hgu⟩
  have hu : u 1 = fun i : t => chartAt V i.val i.val := by
    funext i
    simp [u,orbitSample]
  rw [← hu]
  exact hg

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
local notation "IS" => 𝓘(ℝ,B)

/-- Translate an arbitrary base point to the identity, using the same finite
list of charts for all choices of base point in the group. -/
theorem orbit_local_inverse_at
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l) (a : H) :
    ∃ (t : Finset Y) (g : (t → V) → H),
      ContMDiffAt 𝓘(ℝ,t → V) IH ∞ g (fun i => chartAt V i.val i.val) ∧
      ∀ᶠ h : H in 𝓝 a, g (fun i => chartAt V i.val (h⁻¹ • (a • i.val))) = h := by
  obtain ⟨t,g,hg,he⟩ := orbit_local_inverse (E := E) (V := V) faithful
  refine ⟨t,fun p => a * g p,contMDiffAt_const.mul hg,?_⟩
  have hc : Tendsto (fun h => a⁻¹ * h) (𝓝 a) (𝓝 1) := by
    have hd : ContMDiff IH IH ∞ (fun h => a⁻¹ * h) := contMDiff_const.mul contMDiff_id
    simpa only [inv_mul_cancel] using (hd.continuous.tendsto a)
  filter_upwards [hc.eventually he] with h hh
  simp only [mul_inv_rev,inv_inv,mul_smul] at hh
  rw [hh,mul_inv_cancel_left]

variable [CompactSpace H] [T2Space Y]

theorem mdifferentiableAt_of_inverse_orbits
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (h : ∀ y : Y, MDifferentiableAt IS IY (fun t => (k t)⁻¹ • y) s) :
    MDifferentiableAt IS IH k s := by
  obtain ⟨t,g,hg,he⟩ := orbit_local_inverse_at (E := E) (V := V) faithful (k s)
  let u (r : S) (i : t) := chartAt V i.val ((k r)⁻¹ • (k s • i.val))
  have hu : MDifferentiableAt IS 𝓘(ℝ,t → V) u s := by
    apply mdifferentiableAt_pi_space.mpr
    intro i
    have hc : MDifferentiableAt IY IY (chartAt V i.val) ((k s)⁻¹ • (k s • i.val)) := by
      rw [inv_smul_smul]
      exact (mdifferentiable_chart i.val).mdifferentiableAt (mem_chart_source _ _)
    exact hc.comp s (h (k s • i.val))
  have hk : ContinuousAt k s :=
    continuousAt_of_inverse_orbits (E := E) (V := V) faithful (fun y => (h y).continuousAt)
  have hd : ContMDiffAt 𝓘(ℝ,t → V) IH ∞ g (u s) := by simpa only [u,inv_smul_smul] using hg
  apply ((hd.mdifferentiableAt (by simp)).comp s hu).congr_of_eventuallyEq
  exact (hk.eventually he).mono fun _ hx => hx.symm

theorem contMDiffAt_of_inverse_orbits
    (faithful : ∀ h l : H, (∀ y : Y, h • y = l • y) → h = l)
    (h : ∀ y : Y, ContMDiffAt IS IY ∞ (fun t => (k t)⁻¹ • y) s) :
    ContMDiffAt IS IH ∞ k s := by
  obtain ⟨t,g,hg,he⟩ := orbit_local_inverse_at (E := E) (V := V) faithful (k s)
  let u (r : S) (i : t) := chartAt V i.val ((k r)⁻¹ • (k s • i.val))
  have hu : ContMDiffAt IS 𝓘(ℝ,t → V) ∞ u s := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have hc : ContMDiffAt IY IY ∞ (chartAt V i.val) ((k s)⁻¹ • (k s • i.val)) := by
      rw [inv_smul_smul]
      exact (contMDiffOn_chart (I := IY) (n := ∞) (x := i.val)).contMDiffAt
        ((chartAt V i.val).open_source.mem_nhds (mem_chart_source _ _))
    exact hc.comp s (h (k s • i.val))
  have hk : ContinuousAt k s :=
    continuousAt_of_inverse_orbits (E := E) (V := V) faithful (fun y => (h y).continuousAt)
  have hd : ContMDiffAt 𝓘(ℝ,t → V) IH ∞ g (u s) := by simpa only [u,inv_smul_smul] using hg
  apply (hd.comp s hu).congr_of_eventuallyEq
  exact (hk.eventually he).mono fun _ hx => hx.symm

end NonlinearBKNMorphism.Coupling.Associated
