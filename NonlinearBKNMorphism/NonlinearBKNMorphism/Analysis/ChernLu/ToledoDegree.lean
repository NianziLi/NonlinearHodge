import NonlinearBKNMorphism.Analysis.ChernLu.AntiMilnor
import NonlinearBKNMorphism.Cohomology.Sections.HomotopyDegree
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Homotopy invariance of the sectional Toledo number

On a curve the penultimate power of the base form is the constant
zero-th power. The suspended form is closed by isometry and closedness
of the fiber form. Thus arbitrary smooth homotopies of the section maps
preserve the number, even through maps which are not sections.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open MeasureTheory
open scoped Manifold Topology ContDiff

universe u v w

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [ContinuousConstSMul Γ P.carrier]
    (C : A.Charts B V)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hi : Isometric Γ Y η)
    (hd : Subfibrations.ClosedTwo η)
    (hn : Module.finrank ℂ B = 1)
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V

include C hf hη hi hd hn in
theorem toledo_homotopy (u v : SmoothSection B V f)
    (F : ℝ × S → X) (hF : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,B × V) ∞ F)
    (h₀ : ∀ s, F (0,s) = u.map s) (h₁ : ∀ s, F (1,s) = v.map s) :
    toledo A u Ω hΩ η = toledo A v Ω hΩ η := by
  let H := ProductLift.connection A C hf
  have hs : Subfibrations.SmoothTwo (totalForm A η (B := B) (V := V)) :=
    total_smooth A H C η hη hi
  have hc : Subfibrations.ClosedTwo (totalForm A η (B := B) (V := V)) :=
    total_closed A H C η hη hi hd
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  have hΩ' : ClosedPowerOn Ω (Module.finrank ℂ B - 1) := by
    rw [hn]
    exact closedPowerOn_zero Ω
  have he := twoDegree_eq_of_exact_sub Ω hΩ hn' hΩ' (hs.pull v.smooth) (hs.pull u.smooth)
    (Homotopy.exact_pullback_sub hF hs hc h₁ h₀)
  exact congrArg ((2 * Real.pi)⁻¹ * ·) he.symm

section Interpolation

/-- A smooth interpolation of two points which commutes with the given
action on the fiber. This is a condition on the target alone. -/
structure Interpolation (Γ : Type*) [Group Γ] (Y : ComplexManifold.{u}) [MulAction Γ Y.carrier] where
  map : ℝ × Y.carrier × Y.carrier → Y.carrier
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Y.model).prod 𝓘(ℝ,Y.model))) 𝓘(ℝ,Y.model) ∞ map
  start : ∀ y z, map (0,y,z) = y
  finish : ∀ y z, map (1,y,z) = z
  equivariant : ∀ (γ : Γ) t y z, map (t,γ • y,γ • z) = γ • map (t,y,z)

variable (J : Interpolation Γ Y) (u v : SmoothSection B V f)

def interpolate (z : ℝ × S) : X :=
  let p := (A.onto z.2).choose
  A.display p (J.map (z.1,A.read p (u.map z.2),A.read p (v.map z.2)))

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [ContinuousConstSMul Γ P.carrier] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S] [CompactSpace S] in
theorem interpolate_eq (z : ℝ × S) (p : P.carrier) (hp : A.π p = z.2) :
    interpolate A J u v z =
      A.display p (J.map (z.1,A.read p (u.map z.2),A.read p (v.map z.2))) := by
  let q := (A.onto z.2).choose
  have hq : A.π q = z.2 := (A.onto z.2).choose_spec
  obtain ⟨γ,rfl⟩ := A.transitive q p (hq.trans hp.symm)
  have he (w : SmoothSection B V f) : A.read (γ • q) (w.map z.2) = γ • A.read q (w.map z.2) := by
    have h := A.display_read q (w.map z.2) ((w.right _).trans hq.symm)
    apply A.display_injective (γ • q)
    rw [A.orbit,h,A.display_read _ _ ((w.right _).trans hp.symm)]
  rw [he u,he v,J.equivariant,A.orbit]
  rfl

omit [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] in
include C in
private theorem product_smooth :
    ContMDiff (𝓘(ℝ,P.model).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,B × V) ∞ (Function.uncurry A.display) := by
  let _ : ChartedSpace (P.model × Y.model) (P.carrier × Y.carrier) :=
    prodChartedSpace P.model P.carrier Y.model Y.carrier
  let _ : IsManifold 𝓘(ℂ,P.model × Y.model) 1 (P.carrier × Y.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℂ,P.model).prod 𝓘(ℂ,Y.model)) 1 (P.carrier × Y.carrier))
  have h : MDifferentiable 𝓘(ℂ,P.model × Y.model) 𝓘(ℂ,B × V) (Function.uncurry A.display) := by
    rw [modelWithCornersSelf_prod]
    exact C.product
  have h' : ContMDiff 𝓘(ℝ,P.model × Y.model) 𝓘(ℝ,B × V) ∞ (Function.uncurry A.display) :=
    fun _ => smooth_of_germ (Filter.Eventually.of_forall h)
  rw [modelWithCornersSelf_prod] at h'
  exact h'

variable (hs : ∀ p, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,P.model) ∞ (C.branch p) (A.π p))

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S] in
include C hf hs in
theorem interpolate_smooth :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,B × V) ∞ (interpolate A J u v) := by
  rintro ⟨t,s⟩
  obtain ⟨p,rfl⟩ := A.onto s
  let z := (t,A.π p)
  let H := ProductLift.connection A C hf
  let I := 𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)
  have h₁ : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ Prod.fst z := contMDiffAt_fst
  have h₂ : ContMDiffAt I 𝓘(ℝ,B) ∞ Prod.snd z := contMDiffAt_snd
  have hr (w : SmoothSection B V f) : ContMDiffAt I 𝓘(ℝ,Y.model) ∞
      (fun x : ℝ × S => A.read p (w.map x.2)) z :=
    ((read_smooth A H C p (w.map (A.π p)) (w.right _)).self_of_nhds.comp z ((w.smooth _).comp z h₂))
  have hJ := (J.smooth _).comp z (h₁.prodMk ((hr u).prodMk (hr v)))
  have hp := (hs p).comp z h₂
  apply ((product_smooth A C _).comp z (hp.prodMk hJ)).congr_of_eventuallyEq
  have ht : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  filter_upwards [h₂.continuousAt.eventually (C.right p),
    h₂.continuousAt.eventually (ht.eventually (A.inverse p))] with a ha ha'
  let q := C.branch p a.2
  have hq : A.π q = a.2 := ha
  have he (w : SmoothSection B V f) : A.read p (w.map a.2) = A.read q (w.map a.2) := by
    let y := A.read q (w.map a.2)
    have h : A.display q y = w.map a.2 := A.display_read q _ ((w.right _).trans hq.symm)
    exact (congrArg (A.read p) h.symm).trans (ha' y)
  rw [interpolate_eq A J u v a q hq]
  change _ = A.display q (J.map (a.1,A.read p (u.map a.2),A.read p (v.map a.2)))
  rw [he u,he v]

include C hf hη hi hd hn hs J in
theorem toledo_eq_of_interpolation :
    toledo A u Ω hΩ η = toledo A v Ω hΩ η := by
  refine toledo_homotopy A C hf Ω hΩ η hη hi hd hn u v _
    (interpolate_smooth A C hf J u v hs) ?_ ?_
  · intro s
    obtain ⟨p,rfl⟩ := A.onto s
    rw [interpolate_eq A J u v _ p rfl]
    exact (congrArg (A.display p) (J.start _ _)).trans (A.display_read p _ (u.right _))
  · intro s
    obtain ⟨p,rfl⟩ := A.onto s
    rw [interpolate_eq A J u v _ p rfl]
    exact (congrArg (A.display p) (J.finish _ _)).trans (A.display_read p _ (v.right _))

end Interpolation

end NonlinearBKNMorphism.ChernLu.Normal.Anti

