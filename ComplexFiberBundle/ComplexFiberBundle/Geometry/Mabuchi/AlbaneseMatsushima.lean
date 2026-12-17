import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseSplitting

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

local notation "E" => Coord n

open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}

/-- The infinitesimal Albanese kernel, with the complex structure of the
ambient space of global holomorphic vector fields. -/
def albaneseFields (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] : Submodule ℂ (holFields (Coord n) Y) where
  carrier := {Z | KillsOneForms (patchField Z)}
  zero_mem' := by
    intro α hα c z hz
    have h : patchField (0 : holFields (Coord n) Y) c z = 0 := by
      unfold patchField
      exact map_zero _
    rw [h,map_zero]
  add_mem' := by
    intro V W hv hw α hα c z hz
    rw [patch_add,map_add,hv _ hα c z hz,hw _ hα c z hz,add_zero]
  smul_mem' := by
    intro a V hv α hα c z hz
    rw [patch_csmul,map_smul,hv _ hα c z hz,smul_zero]

/-- The local infinitesimal criterion integrates to actual invariance,
using the group law for the entire flow. -/
theorem hamiltonian_preserves (ho : Kahler om)
    (F : HolFlow n Y) {Z : holFields E Y} (hZ : Generates Z F)
    (h : Hamiltonian om Z) : ∀ t, pull (F.φ t) om = om := by
  obtain ⟨f,hf,he⟩ := h
  have hd (c : Patch n Y) (z : E) (hz : z ∈ c.dom) (v w : E) :
      HasDerivAt (fun t => pull (F.φ t) om c z v w) 0 0 := by
    have eq : (fun s => om c s (F.W c s)) =ᶠ[𝓝 z] differential f c := by
      filter_upwards [c.openDom.mem_nhds hz] with s hs
      rw [hZ c s hs]
      exact (he c s hs).symm
    have p := derivative_pull ho F c z hz v w
    have ee : localExterior (fun s => om c s (F.W c s)) z v w = 0 := by
      rw [localExterior,eq.fderiv_eq]
      exact differential_closed hf c z hz v w
    rwa [ee] at p
  have mul (a b : ℝ) (c : Patch n Y) :
      pull (F.φ (a+b)) om c = pull (F.φ a) om (move (F.φ b) c) := by
    have e : move (F.φ (a+b)) c = move (F.φ a) (move (F.φ b) c) := by
      cases c
      simp only [move,Function.comp_def,F.add]
    exact congrArg om e
  intro t
  funext c z
  by_cases hz : z ∈ c.dom
  · ext v w
    let g := fun s => pull (F.φ s) om c z v w
    have hg (s : ℝ) : HasDerivAt g 0 s := by
      have h₀ := hd (move (F.φ s) c) z hz v w
      have hu : HasDerivAt (fun r : ℝ => r - s) 1 s :=
        (hasDerivAt_id' s).sub_const s
      have ha : HasDerivAt (fun r => pull (F.φ r) om (move (F.φ s) c) z v w) 0 (s - s) :=
        by rw [sub_self]; exact h₀
      have h := ha.scomp (h := fun r => r - s) s hu
      have h' : HasDerivAt (fun r => pull (F.φ (r-s)) om (move (F.φ s) c) z v w) 0 s :=
        by simpa [Function.comp_def] using h
      apply h'.congr_of_eventuallyEq
      filter_upwards with r
      change pull (F.φ r) om c z v w = pull (F.φ (r-s)) om (move (F.φ s) c) z v w
      rw [← mul,sub_add_cancel]
    have h' : g t = g 0 := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
      (fun s _ => (hg s).deriv) (mem_univ _) (mem_univ _)
    unfold g at h'
    rwa [pull_zero] at h'
  · exact ((ho.1 (move (F.φ t) c)).2.1 z hz).trans ((ho.1 c).2.1 z hz).symm

variable [ConnectedSpace Y]

theorem hamiltonian_characterization (ho : Kahler om) (Z : holFields E Y) :
    Z ∈ hamiltonians om ↔ Z ∈ albaneseFields n Y ∧
      ∀ F : HolFlow n Y, Generates Z F → ∀ t, pull (F.φ t) om = om := by
  rw [mem_hamiltonians]
  constructor
  · intro h
    exact ⟨vanishing_of_hamiltonian ho h,fun F hF => hamiltonian_preserves ho F hF h⟩
  · rintro ⟨h,hk⟩
    obtain ⟨F,hF⟩ := compactHolomorphicFlow Z
    have hh : Generates Z F := by intro c x hx; rw [hF]
    exact hamiltonianOfGenerator ho F hh (hk F hh) (by rw [hF]; exact h)

/-- The actual map (U,V) ↦ U + iV, rather than a dimension equality. -/
def complexifyHamiltonians (om : Forms n Y) :
    (hamiltonians om × hamiltonians om) →ₗ[ℝ] holFields E Y where
  toFun x := x.1.val + Complex.I • x.2.val
  map_add' x y := by
    change (x.1.val + y.1.val) + Complex.I • (x.2.val + y.2.val) = _
    rw [smul_add]
    abel
  map_smul' r x := by
    change r • x.1.val + Complex.I • (r • x.2.val) =
      r • (x.1.val + Complex.I • x.2.val)
    rw [smul_add,smul_comm Complex.I r]

/-- The stabilizer fields form a real form of the infinitesimal
Albanese kernel, even when the Kähler class is not integral. -/
theorem albaneseMatsushima (ho : Kahler om)
    (hc : ∃ r : ℝ, ∀ c : Patch n Y, ∀ z ∈ c.dom, scalar (om c) z = r) :
    (∀ Z : holFields E Y, Z ∈ hamiltonians om ↔ Z ∈ albaneseFields n Y ∧
      ∀ F : HolFlow n Y, Generates Z F → ∀ t, pull (F.φ t) om = om) ∧
    Function.Injective (complexifyHamiltonians om) ∧
    LinearMap.range (complexifyHamiltonians om) = (albaneseFields n Y).restrictScalars ℝ := by
  refine ⟨hamiltonian_characterization ho,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change u.val + Complex.I • v.val = 0 at h
    have hv : Complex.I • v.val ∈ hamiltonians om := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact (hamiltonians om).neg_mem u.property
    have e := totally_real ho v.property hv
    rw [e,smul_zero,add_zero] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext e)
  · ext Z
    constructor
    · rintro ⟨⟨u,v⟩,rfl⟩
      exact (albaneseFields n Y).add_mem ((hamiltonian_characterization ho _).mp u.property).1
        ((albaneseFields n Y).smul_mem Complex.I ((hamiltonian_characterization ho _).mp v.property).1)
    · intro h
      obtain ⟨u,v,e⟩ := split_albanese ho hc Z h
      exact ⟨(u,v),e⟩

end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
