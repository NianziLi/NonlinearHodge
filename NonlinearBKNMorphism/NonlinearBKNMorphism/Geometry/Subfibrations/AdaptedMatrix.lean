import Mathlib

/-!
A surjection from an ambient vector space and an immersion transverse to
its kernel determine a flag. A fixed complement to the immersion at one
point supplies adapted coordinates on a whole neighborhood.
-/

open scoped Manifold ContDiff Topology
open Filter Set
noncomputable section

namespace NonlinearBKNMorphism.Subfibrations

abbrev RankModel (𝕜 : Type*) (n : ℕ) := Fin n → 𝕜

namespace Adapted

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B D G : Type*}
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

local notation "W" => RankModel 𝕜 (Module.finrank 𝕜 D - Module.finrank 𝕜 B)
local notation "N" => RankModel 𝕜 (Module.finrank 𝕜 G - Module.finrank 𝕜 D)
local notation "R" => B × W × N

variable [FiniteDimensional 𝕜 D] [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 B]

omit [FiniteDimensional 𝕜 D] in
theorem choose_quotient (d : D →L[𝕜] G) (hd : Function.Injective d) :
    ∃ r : G →L[𝕜] N, ∀ v, r v = 0 ↔ v ∈ d.range := by
  let L := d.range
  have he : Module.finrank 𝕜 L = Module.finrank 𝕜 D :=
    (LinearEquiv.ofInjective d.toLinearMap hd).finrank_eq.symm
  have hr : Module.finrank 𝕜 (G ⧸ L) = Module.finrank 𝕜 N := by
    rw [Submodule.finrank_quotient,he]
    simp [RankModel]
  let e := LinearEquiv.ofFinrankEq (G ⧸ L) N hr
  refine ⟨(e.toLinearMap.comp L.mkQ).toContinuousLinearMap, fun v => ?_⟩
  change e (L.mkQ v) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero L

omit [FiniteDimensional 𝕜 D] in
theorem choose_split (d : D →L[𝕜] G) (hd : Function.Injective d) :
    ∃ a : G →L[𝕜] D, ∀ v, a (d v) = v := by
  obtain ⟨a,ha⟩ := d.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hd)
  exact ⟨a.toContinuousLinearMap,fun v => LinearMap.congr_fun ha v⟩

omit [FiniteDimensional 𝕜 B] in
theorem choose_kernel (π : D →L[𝕜] B) (hπ : Function.Surjective π) :
    ∃ q : D →L[𝕜] W, ∀ v, π v = 0 → q v = 0 → v = 0 := by
  let L := π.ker
  have hr : Module.finrank 𝕜 L = Module.finrank 𝕜 W := by
    have h := π.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hπ,finrank_top] at h
    simp only [RankModel,Module.finrank_pi,Fintype.card_fin]
    change Module.finrank 𝕜 L = Module.finrank 𝕜 D - Module.finrank 𝕜 B
    change Module.finrank 𝕜 B + Module.finrank 𝕜 L = Module.finrank 𝕜 D at h
    omega
  let e := LinearEquiv.ofFinrankEq L W hr
  obtain ⟨q,hq⟩ := e.toLinearMap.exists_extend
  refine ⟨q.toContinuousLinearMap,fun v hv hqv => ?_⟩
  have H : e ⟨v,hv⟩ = 0 := (LinearMap.congr_fun hq ⟨v,hv⟩).symm.trans hqv
  exact congrArg Subtype.val (e.map_eq_zero_iff.mp H)

omit [CompleteSpace 𝕜] in
theorem dimension (d : D →L[𝕜] G) (p : G →L[𝕜] B) (hd : Function.Injective d)
    (hp : Function.Surjective (p.comp d)) : Module.finrank 𝕜 G = Module.finrank 𝕜 R := by
  have h₁ := LinearMap.finrank_le_finrank_of_injective (f := d.toLinearMap) hd
  have h₂ := LinearMap.finrank_le_finrank_of_surjective (f := (p.comp d).toLinearMap) hp
  simp only [RankModel,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
  omega

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace T] [ChartedSpace E T]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 D]
  [FiniteDimensional 𝕜 G] in
private theorem smooth_prod {f : T → G →L[𝕜] D} {g : T → G →L[𝕜] B} {x : T}
    (hf : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] D) ∞ f x)
    (hg : ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] B) ∞ g x) :
    ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] D × B) ∞ (fun y => (f y).prod (g y)) x :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := 𝕜) (E := G) (F := D) (G := B) 𝕜).toContinuousLinearEquiv.contDiff.contDiffAt.comp_contMDiffAt
    (hf.prodMk_space hg)

private theorem invertible {d : D →L[𝕜] G} {p : G →L[𝕜] B}
    (hd : Function.Injective d) (hp : Function.Surjective (p.comp d))
    {c : G →L[𝕜] R} (hi : Function.Injective c) : c.IsInvertible := by
  have he : Module.finrank 𝕜 G = Module.finrank 𝕜 R := dimension d p hd hp
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := c.toLinearMap) he).mp hi
  exact ⟨(LinearEquiv.ofBijective c.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv,rfl⟩

set_option maxHeartbeats 420000 in
/-- The first coordinate is the projection to the base. The last
coordinate vanishes exactly on the image of the differential. -/
theorem matrix {d : T → D →L[𝕜] G} {p : T → G →L[𝕜] B} {x : T}
    (hd : Function.Injective (d x)) (hp : Function.Surjective ((p x).comp (d x)))
    (hd' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,D →L[𝕜] G) ∞ d y)
    (hp' : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] B) ∞ p y) :
    ∃ c : T → G →L[𝕜] R, ∀ᶠ y in 𝓝 x, (c y).IsInvertible ∧
      ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] R) ∞ c y ∧
      (∀ v, (c y v).1 = p y v) ∧ (∀ v, (c y v).2.2 = 0 ↔ v ∈ (d y).range) := by
  let _ := FiniteDimensional.completeSpace 𝕜 G
  obtain ⟨a,ha⟩ := choose_split _ hd
  obtain ⟨q,hq⟩ := choose_kernel _ hp
  obtain ⟨r,hr⟩ := choose_quotient _ hd
  let Y (z : T) := ContinuousLinearMap.id 𝕜 G + (d z - d x).comp a
  have hY : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] G) ∞ Y y := by
    filter_upwards [hd'] with y hy
    exact contMDiffAt_const.add ((hy.sub contMDiffAt_const).clm_comp contMDiffAt_const)
  have he (z : T) (v : D) : Y z (d x v) = d z v := by simp [Y,ha]
  have inv : (Y x).IsInvertible := by
    exact ⟨ContinuousLinearEquiv.refl 𝕜 G,by ext; simp [Y]⟩
  have hinv := hY.self_of_nhds.continuousAt.eventually inv.eventually_nhds
  let c (z : T) := (p z).prod ((q.comp a).prod (r.comp (Y z).inverse))
  have hc (z : T) (hz : (Y z).IsInvertible) (v : G) :
      (c z v).2.2 = 0 ↔ v ∈ (d z).range := by
    change r ((Y z).inverse v) = 0 ↔ _
    rw [hr]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,(he z w).symm.trans (hz.inverse_apply_eq.mp hw.symm).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨w,(hz.inverse_apply_eq.mpr (he z w).symm).symm⟩
  have hi : Function.Injective (c x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    obtain ⟨w,rfl⟩ := (hc x inv v).mp (congrArg (fun z : R => z.2.2) hv)
    have h₁ : (p x).comp (d x) w = 0 := congrArg Prod.fst hv
    have h₂ : q (a (d x w)) = 0 := congrArg (fun z : R => z.2.1) hv
    rw [ha] at h₂
    rw [hq w h₁ h₂,map_zero]
  have hci : (c x).IsInvertible :=
    invertible (d := d x) (p := p x) (c := c x) hd hp hi
  have hcd : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(𝕜,E) 𝓘(𝕜,G →L[𝕜] R) ∞ c y := by
    filter_upwards [hY,hinv,hp'] with y hy hyi hpy
    exact smooth_prod hpy (smooth_prod (contMDiffAt_const (c := q.comp a))
      ((contMDiffAt_const (c := r)).clm_comp (hyi.contDiffAt_map_inverse.comp_contMDiffAt hy)))
  refine ⟨c,?_⟩
  filter_upwards [hcd.self_of_nhds.continuousAt.eventually hci.eventually_nhds,hcd,hinv]
    with y h₁ h₂ h₃
  exact ⟨h₁,h₂,fun _ => rfl,hc y h₃⟩

end Adapted
end NonlinearBKNMorphism.Subfibrations
