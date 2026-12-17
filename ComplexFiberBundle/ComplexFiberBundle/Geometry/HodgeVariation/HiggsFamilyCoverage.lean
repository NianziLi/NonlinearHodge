import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySpeeds

noncomputable section
open Set Filter
open scoped Topology Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

set_option maxHeartbeats 2400000

variable {X : Type*} {r : Plots X} (C : GeometricChart r)

/-- A single family whose coordinate velocities exhaust the tangent space
at a specified point. The arcs may be taken in the original parameter. -/
def FullAt {P : Parameter} (w : P.Pts → X) (x : C.D.Pts) : Prop :=
  ∀ v : Coord C.D.dim, ∃ (γ : ℂ → P.Pts) (b : ℂ → C.D.Pts),
    DifferentiableAt ℂ (fun s => (γ s).val) 0 ∧
    (∀ᶠ s in 𝓝 0, C.c (b s) = w (γ s)) ∧
    b 0 = x ∧ HasDerivAt (fun s => (b s).val) v 0

/-- The family need only cover a neighborhood set-theoretically.
It may be ramified and may extend beyond the selected coarse chart. -/
theorem closure_full (hr : ParamStable r)
    {U : Set (Coord C.D.dim)} {hU : IsOpen U}
    {w : (openParam U hU).Pts → X} (hw : r (openParam U hU) w)
    (x : C.D.Pts) (hx : C.c ⁻¹' range w ∈ 𝓝 x) :
    x ∈ closure {y | FullAt (P := openParam U hU) C w y} := by
  let Q := openParam U hU
  have hQ : IsOpen Q.region := hU
  have hs := Descent.family_map hr Q w hw
  let A := w ⁻¹' range C.c
  have hA : IsOpen A := saturated_preimage_open C.open_range hs
  let P := paramPart Q A hA
  have hP : IsOpen P.region := hQ.isOpenMap_subtype_val _ hA
  obtain ⟨a,ha,he⟩ := C.inverse_on_plot hr hs
  let b : P.Pts → Coord P.dim := fun y => (a y).val
  have hb : ∀ y, ParamAt P b y := ha.2
  rw [mem_closure_iff]
  intro V hV hxV
  let B := V ∩ interior (C.c ⁻¹' range w)
  have hxB : x ∈ B := ⟨hxV,mem_interior_iff_mem_nhds.mpr hx⟩
  let W := Subtype.val '' B
  have hW : IsOpen W := C.openD.isOpenMap_subtype_val B (hV.inter isOpen_interior)
  have hi : W ⊆ range b := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := show z ∈ C.c ⁻¹' range w from interior_subset hz.2
    have hy' : y ∈ A := ⟨z,hy.symm⟩
    let p : P.Pts := ⟨y.val,y,hy',rfl⟩
    have ep : pin Q A hA p = y := Subtype.ext rfl
    have ea : C.c (a p) = C.c z := (he p).trans ((congrArg w ep).trans hy)
    exact ⟨p,congrArg Subtype.val (C.inj ea)⟩
  obtain ⟨p,hp,hvel⟩ :=
    all_speeds_in_open hP b hb W hW ⟨x.val,x,hxB,rfl⟩ hi
  obtain ⟨z,hz,hez⟩ := hp
  have ez : z = a p := Subtype.ext hez
  subst z
  refine ⟨a p,hz.1,?_⟩
  intro v
  obtain ⟨γ,h₀,hγ,hd⟩ := hvel v
  exact ⟨fun s => pin Q A hA (γ s),fun s => a (γ s),hγ,
    Eventually.of_forall (fun s => he (γ s)),congrArg a h₀,hd⟩

/-- An open equal-dimensional family covers the point. No infinitesimal
condition occurs here. In particular finite orbifold charts qualify. -/
def Covered (x : C.D.Pts) : Prop :=
  ∃ (U : Set (Coord C.D.dim)) (hU : IsOpen U) (w : (openParam U hU).Pts → X),
    r (openParam U hU) w ∧ C.c ⁻¹' range w ∈ 𝓝 x

theorem isOpen_covered : IsOpen {x | Covered C x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U,hU,w,hw,hw'⟩ := hx
  filter_upwards [eventually_eventually_nhds.mpr hw'] with y hy
  exact ⟨U,hU,w,hw,hy⟩

theorem covered_of_open_image {U : Set (Coord C.D.dim)} {hU : IsOpen U}
    {w : (openParam U hU).Pts → X} (hw : r (openParam U hU) w)
    (ho : PlotOpen r (range w)) {x : C.D.Pts} (hx : C.c x ∈ range w) :
    Covered C x :=
  ⟨U,hU,w,hw,(saturated_preimage_open ho C.saturated).mem_nhds hx⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
