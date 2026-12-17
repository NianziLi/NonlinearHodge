import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

noncomputable section
open Filter
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426 (tangentD)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback (Coord Bilinear)
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK (scalar logDens curv)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  {M N L : Type} [TopologicalSpace M] [ChartedSpace V M]
  [TopologicalSpace N] [ChartedSpace W N]
  [TopologicalSpace L] [ChartedSpace U L] {n : ℕ}

/-- Pull back a real 2-tensor by the complex tangent map. -/
def pullAlong (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V M]
    (e : M → N) (η : N → Form W) (x : M) : Form V :=
  let d := (tangentD ℂ V W e x).restrictScalars ℝ
  (η (e x)).bilinearComp d d

theorem pullAlong_comp {e : M → N} {j : N → L} {x : M}
    (he : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,W) e x)
    (hj : MDifferentiableAt 𝓘(ℂ,W) 𝓘(ℂ,U) j (e x))
    (η : L → Form U) :
    pullAlong V e (pullAlong W j η) x = pullAlong V (j ∘ e) η x := by
  have h : tangentD ℂ V U (j ∘ e) x = (tangentD ℂ W U j (e x)).comp
      (tangentD ℂ V W e x) := mfderiv_comp x hj he
  unfold pullAlong
  rw [h]
  rfl

/-- Germ of a holomorphic parametrization with holomorphic local inverse. -/
def CoordinateAt (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V M]
    (φ : Coord n → M) (z : Coord n) : Prop :=
  ∃ ψ : M → Coord n,
    (∀ᶠ t in 𝓝 z, ψ (φ t) = t ∧ MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,V) φ t) ∧
    (∀ᶠ x in 𝓝 (φ z), φ (ψ x) = x ∧ MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,Coord n) ψ x)

theorem CoordinateAt.map {φ : Coord n → M} {z : Coord n} (h : CoordinateAt V φ z)
    (e : M ≃ₜ N) (he : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) e)
    (hi : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,V) e.symm) : CoordinateAt W (e ∘ φ) z := by
  obtain ⟨ψ,hφ,hψ⟩ := h
  refine ⟨ψ ∘ e.symm, ?_, ?_⟩
  · filter_upwards [hφ] with t ht
    exact ⟨by simpa only [Function.comp_apply,e.symm_apply_apply] using ht.1,
      (he _).comp t ht.2⟩
  · have hh : Tendsto e.symm (𝓝 ((e ∘ φ) z)) (𝓝 (φ z)) := by
      simpa only [Function.comp_apply,e.symm_apply_apply] using (e.symm.continuous.tendsto (e (φ z)))
    filter_upwards [hh.eventually hψ] with y hy
    exact ⟨by simp only [Function.comp_apply,hy.1,e.apply_symm_apply], hy.2.comp y (hi _)⟩

theorem scalar_germ {A B : Coord n → Bilinear n} {z : Coord n}
    (h : A =ᶠ[𝓝 z] B) : scalar A z = scalar B z := by
  have hl : logDens A =ᶠ[𝓝 z] logDens B := h.mono (fun t ht => by simp only [logDens,ht])
  unfold scalar curv
  rw [h.eq_of_nhds, (hl.fderiv (𝕜 := ℝ)).fderiv_eq]

/-- The pointwise Kähler scalar, tested in every holomorphic coordinate germ.
The covering condition ensures that this determines a function uniquely. -/
def ScalarInCharts (n : ℕ) (ω₀ : M → Form V) (f : M → ℝ) : Prop :=
  (∀ x : M, ∃ (φ : Coord n → M) (z : Coord n), CoordinateAt V φ z ∧ φ z = x) ∧
  (∀ (φ : Coord n → M) (z : Coord n), CoordinateAt V φ z →
    scalar (pullAlong (Coord n) φ ω₀) z = f (φ z))

theorem ScalarInCharts.unique {ω₀ : M → Form V} {f g : M → ℝ}
    (hf : ScalarInCharts n ω₀ f) (hg : ScalarInCharts n ω₀ g) : f = g := by
  funext x
  obtain ⟨φ,z,h,rfl⟩ := hf.1 x
  exact (hf.2 φ z h).symm.trans (hg.2 φ z h)

/-- Naturality of the scalar field under holomorphic isometries. Coordinates
on the target pull back through the inverse to genuine source coordinates. -/
theorem ScalarInCharts.transport {ω₀ : M → Form V} {η : N → Form W} {f : M → ℝ}
    (hf : ScalarInCharts n ω₀ f)
    (e : M ≃ₜ N) (he : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,W) e)
    (hi : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,V) e.symm) (hω₀ : pullAlong V e η = ω₀) :
    ScalarInCharts n η (f ∘ e.symm) := by
  constructor
  · intro y
    obtain ⟨φ,z,hφ,hz⟩ := hf.1 (e.symm y)
    exact ⟨e ∘ φ,z,hφ.map e he hi,by simp [hz]⟩
  · intro φ z hφ
    have hsc := hf.2 (e.symm ∘ φ) z (hφ.map e.symm hi he)
    refine Eq.trans (scalar_germ ?_) hsc
    obtain ⟨ψ,h,_⟩ := hφ
    have hcomp : e ∘ (e.symm ∘ φ) = φ := by ext t; simp
    filter_upwards [h] with t ht
    rw [← hω₀, pullAlong_comp ((hi _).comp t ht.2) (he _) η,hcomp]

/-- Coordinate testing is nonvacuous in the manifold dimension, even when
the given atlas uses a different finite-dimensional complex normed space. -/
theorem coordinate_cover [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) ∞ M]
    (hn : n = Module.finrank ℂ V) (x : M) :
    ∃ (φ : Coord n → M) (z : Coord n), CoordinateAt V φ z ∧ φ z = x := by
  let e : Coord n ≃L[ℂ] V := ContinuousLinearEquiv.ofFinrankEq
    (by change Module.finrank ℂ (Fin n → ℂ) = _; rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hn])
  let a := chartAt V x
  let z := e.symm (a x)
  have hx : x ∈ a.source := mem_chart_source V x
  have hz : e z = a x := e.apply_symm_apply _
  have hφ : (a.symm ∘ e) z = x := by rw [Function.comp_apply,hz,a.left_inv hx]
  refine ⟨a.symm ∘ e,z,⟨e.symm ∘ a,?_,?_⟩,hφ⟩
  · have h0 : ∀ᶠ t in 𝓝 z, e t ∈ a.target :=
      e.continuous.continuousAt.eventually (a.open_target.mem_nhds (hz.symm ▸ a.map_source hx))
    filter_upwards [h0] with t ht
    refine ⟨by simp only [Function.comp_apply,a.right_inv ht,e.symm_apply_apply],?_⟩
    exact (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,V)) (chart_mem_atlas V x) ht).comp t
      (e.mdifferentiable t)
  · rw [hφ]
    filter_upwards [a.open_source.mem_nhds hx] with y hy
    refine ⟨by simp only [Function.comp_apply,e.apply_symm_apply,a.left_inv hy],?_⟩
    exact (e.symm.mdifferentiable _).comp y
      (mdifferentiableAt_atlas (I := 𝓘(ℂ,V)) (chart_mem_atlas V x) hy)

theorem scalarInCharts_iff [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) ∞ M]
    (hn : n = Module.finrank ℂ V) (ω₀ : M → Form V) (f : M → ℝ) :
    ScalarInCharts n ω₀ f ↔ ∀ (φ : Coord n → M) (z : Coord n), CoordinateAt V φ z →
      scalar (pullAlong (Coord n) φ ω₀) z = f (φ z) :=
  ⟨fun h => h.2, fun h => ⟨coordinate_cover hn,h⟩⟩

section Patches
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback (Patch Forms complexify RealCoord)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [BorelSpace Y] in
theorem patch_coordinate (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    CoordinateAt (Coord n) c.param z := by
  obtain ⟨ψ,hψ⟩ := c.inverse
  refine ⟨ψ,?_,?_⟩
  · filter_upwards [c.openDom.mem_nhds hz] with t ht
    exact ⟨(hψ t ht).1,c.hol t ht⟩
  · filter_upwards [c.openImage.mem_nhds (Set.mem_image_of_mem c.param hz)] with x hx
    obtain ⟨t,ht,rfl⟩ := hx
    exact ⟨congrArg c.param (hψ t ht).1,(hψ t ht).2⟩

/-- Every holomorphic coordinate germ is realized by a patch. Only its
measurable extension outside the domain needs to be changed. -/
theorem CoordinateAt.to_patch {φ : Coord n → Y} {z : Coord n}
    (h : CoordinateAt (Coord n) φ z) :
    ∃ c : Patch n Y, z ∈ c.dom ∧ c.param =ᶠ[𝓝 z] φ := by
  classical
  obtain ⟨ψ,hφ,hψ⟩ := h
  obtain ⟨A,hA,hoA,hz⟩ := mem_nhds_iff.mp hφ
  obtain ⟨B,hB,hoB,hφz⟩ := mem_nhds_iff.mp hψ
  let D := A ∩ φ ⁻¹' B
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact inter_mem (hoA.mem_nhds ht.1)
      ((hA ht.1).2.continuousAt.preimage_mem_nhds (hoB.mem_nhds ht.2))
  let p := D.piecewise φ (fun _ => φ z)
  have hp (t : Coord n) (ht : t ∈ D) : p t = φ t := Set.piecewise_eq_of_mem D φ _ ht
  have hg (t : Coord n) (ht : t ∈ D) : p =ᶠ[𝓝 t] φ := by
    filter_upwards [ho.mem_nhds ht] with x hx
    exact hp x hx
  have him : IsOpen (p '' D) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t,ht,rfl⟩
    rw [hp _ ht]
    have hψt : ψ (φ t) ∈ D := (hA ht.1).1.symm ▸ ht
    have hne := (hB ht.2).2.continuousAt.preimage_mem_nhds (ho.mem_nhds hψt)
    filter_upwards [hoB.mem_nhds ht.2,hne] with y hy hyt
    exact ⟨ψ y,hyt,(hp _ hyt).trans (hB hy).1⟩
  have hcont : ContinuousOn φ D := fun _ ht => (hA ht.1).2.continuousAt.continuousWithinAt
  have hm : Measurable p := hcont.measurable_piecewise continuousOn_const ho.measurableSet
  have hm' : Continuous (complexify : RealCoord n → Coord n) := by
    unfold complexify
    fun_prop
  have hz' : z ∈ D := ⟨hz,hφz⟩
  refine ⟨⟨D,p,ho,him,hm.comp hm'.measurable,?_,⟨ψ,?_⟩⟩,hz',hg _ hz'⟩
  · exact fun t ht => (hA ht.1).2.congr_of_eventuallyEq (hg _ ht)
  · intro t ht
    rw [hp _ ht]
    exact ⟨(hA ht.1).1,(hB ht.2).2⟩

/-- Agreement of an intrinsic form with its components in patches. -/
def Represents (θ : Y → Form (Coord n)) (om : Forms n Y) : Prop :=
  ∀ c : Patch n Y, ∀ z ∈ c.dom, pullAlong (Coord n) c.param θ z = om c z

theorem scalarInCharts_iff_patches [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {θ : Y → Form (Coord n)} {om : Forms n Y} (h : Represents θ om) (f : Y → ℝ) :
    ScalarInCharts n θ f ↔ ∀ c : Patch n Y, ∀ z ∈ c.dom, scalar (om c) z = f (c.param z) := by
  rw [scalarInCharts_iff (by simp [Coord])]
  constructor
  · intro hf c z hz
    refine Eq.trans (scalar_germ ?_) (hf c.param z (patch_coordinate c hz))
    filter_upwards [c.openDom.mem_nhds hz] with t ht
    exact (h c t ht).symm
  · intro hf φ z hz
    obtain ⟨c,hc,he⟩ := hz.to_patch
    rw [← he.eq_of_nhds, ← hf c z hc]
    apply scalar_germ
    filter_upwards [c.openDom.mem_nhds hc,he.eventuallyEq_nhds] with t ht h₀
    rw [← h c t ht]
    have hd : tangentD ℂ (Coord n) (Coord n) c.param t =
        tangentD ℂ (Coord n) (Coord n) φ t :=
      h₀.mfderiv_eq (I := 𝓘(ℂ,Coord n)) (I' := 𝓘(ℂ,Coord n))
    unfold pullAlong
    rw [h₀.eq_of_nhds,hd]

end Patches

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
