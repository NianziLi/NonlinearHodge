import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianExactDomain

/-!
# Smooth representatives of pushed vertical fields

A field smooth on the pullback along one fiber need not descend as
a family. Its restriction to that fiber nevertheless has a smooth
ambient representative in the original bundle. We read its vertical
component in a trivialization and extend it constantly in the base
coordinate.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance hamRepModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance hamRepModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance hamRepSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance hamRepSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000



open Graphs Set Bundle
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => ModelWithCorners.prod IS IV
local notation "TX" => TangentBundle IX X

section Chart

variable {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)

include tr

private theorem dtr_vertical (x : X) (hx : x ∈ e.source) (v : B × V)
    (hv : Global.D (B × V) B P.f x v = 0) :
    mfderiv IY IX e.symm (P.f x,(e x).2)
      (0,Global.D (B × V) V (fun z => (e z).2) x v) = v := by
  let f (z : X) := (P.f z,(e z).2)
  have hs := ((trivialization_smooth tr).1.contMDiffAt
    (e.open_source.mem_nhds hx)).snd.mdifferentiableAt (by simp)
  have h₁ := (P.smooth x).mdifferentiableAt (by simp)
  have ht : f x ∈ e.target := by
    rw [show f x = e x from Prod.ext (tr.over_base _ hx).symm rfl]
    exact e.map_source hx
  have h₂ := ((trivialization_smooth tr).2.contMDiffAt
    (e.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hid : e.symm ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.eventually_mem hx] with z hz
    have hz' : f z = e z := Prod.ext (tr.over_base z hz).symm rfl
    exact (congrArg e.symm hz').trans (e.left_inv hz)
  have h := mfderiv_comp x (f := f) h₂ (h₁.prodMk hs)
  rw [hid.mfderiv_eq,mfderiv_id] at h
  have hd : mfderiv IX IY f x v = (0,Global.D (B × V) V (fun z => (e z).2) x v) := by
    refine (DFunLike.congr_fun (mfderiv_prodMk h₁ hs) v).trans ?_
    exact Prod.ext hv rfl
  refine Eq.trans ?_ (DFunLike.congr_fun h.symm v)
  exact congrArg (mfderiv IY IX e.symm (f x)) hd.symm

private theorem extend_in_chart {s : S} (hs : s ∈ U)
    (W : {x : X // P.f x = s} → B × V)
    (hv : ∀ x, Global.D (B × V) B P.f x.val (W x) = 0)
    (hw : ContMDiff IV ((IX).prod IX) ∞ (fun y =>
      (⟨(RealFiber.equiv P tr hs y).val,W (RealFiber.equiv P tr hs y)⟩ : TX))) :
    ∃ F : (x : X) → TangentSpace IX x,
      (∀ x, P.f x = s → ContMDiffAt IX ((IX).prod IX) ∞ (fun t => (⟨t,F t⟩ : TX)) x) ∧
      FiberComoment.along P.f F s = W := by
  let a := RealFiber.equiv P tr hs
  let b (x : X) := (e x).2
  let Z (y : Y) : TangentSpace IV y :=
    Global.D (B × V) V b (a y).val (W (a y))
  have hZ : ContMDiff IV ((IV).prod IV) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle IV Y)) := by
    intro y
    have hx : (a y).val ∈ e.source := e.map_target (RealFiber.in_target P tr hs y)
    have hd : ContMDiffAt IX IV ∞ b (a y).val :=
      ((trivialization_smooth tr).1.contMDiffAt (e.open_source.mem_nhds hx)).snd
    have h := (hd.contMDiffAt_tangentMap (X := ⟨(a y).val,W (a y)⟩) (m := ∞)
      (by simp)).comp y (hw y)
    apply h.congr_of_eventuallyEq
    filter_upwards with z
    change (⟨z,Z z⟩ : TangentBundle IV Y) = ⟨b (a z).val,Z z⟩
    have he : b (a z).val = z := a.symm_apply_apply z
    exact congrArg (fun w => (⟨w,Z z⟩ : TangentBundle IV Y)) he.symm
  let F (x : X) : TangentSpace IX x :=
    mfderiv IY IX e.symm (P.f x,b x) (0,Z (b x))
  refine ⟨F,?_,?_⟩
  · intro x hx
    have he : x ∈ e.source := by rw [tr.source_eq,mem_preimage,hx]; exact hs
    have ht := RealFiber.in_target P tr (show P.f x ∈ U from hx.symm ▸ hs) (b x)
    let q : X → TangentBundle IS S × TangentBundle IV Y :=
      fun u => (⟨P.f u,0⟩,⟨b u,Z (b u)⟩)
    have hq : ContMDiffAt IX (((IS).prod IS).prod ((IV).prod IV)) ∞ q x :=
      (((contMDiff_zeroSection ℝ (TangentSpace IS : S → Type u)).comp P.smooth) x).prodMk
        ((hZ _).comp x (((trivialization_smooth tr).1.contMDiffAt (e.open_source.mem_nhds he)).snd))
    let l := (equivTangentBundleProd IS S IV Y).symm
    have hl : ContMDiff (((IS).prod IS).prod ((IV).prod IV)) ((IY).prod IX) ∞ l :=
      contMDiff_equivTangentBundleProd_symm
    have hd := ((trivialization_smooth tr).2.contMDiffAt
      (e.open_target.mem_nhds ht)).contMDiffAt_tangentMap (X := l (q x)) (m := ∞) (by simp)
    apply (hd.comp x ((hl _).comp x hq)).congr_of_eventuallyEq
    filter_upwards [e.open_source.eventually_mem he] with z hz
    change (⟨z,F z⟩ : TX) = ⟨e.symm (P.f z,b z),F z⟩
    have h : (P.f z,b z) = e z := Prod.ext (tr.over_base z hz).symm rfl
    exact congrArg (fun w => (⟨w,F z⟩ : TX)) ((congrArg e.symm h).trans (e.left_inv hz)).symm
  · funext x
    have hx : x.val ∈ e.source := by rw [tr.source_eq,mem_preimage,x.property]; exact hs
    have e₀ : a (b x.val) = x := a.apply_symm_apply x
    have e₁ : Z (b x.val) = Global.D (B × V) V b x.val (W x) :=
      congrArg (fun t => Global.D (B × V) V b t.val (W t)) e₀
    change mfderiv IY IX e.symm (P.f x.val,b x.val) (0,Z (b x.val)) = _
    rw [e₁]
    exact dtr_vertical P tr x.val hx (W x) (hv x)

end Chart

omit [T2Space M] [SecondCountableTopology M] in
/-- A vertical pushforward along a single fiber is represented by an
ambient field that is smooth at every point of this fiber. -/
theorem push_representative (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    (∀ t, π₁ t = y → ContMDiffAt IE ((IE).prod IE) ∞
      (fun u => (⟨u,A u⟩ : TangentBundle IE C)) t) →
    (∀ x, Global.D (B × V) B P.f x.val
      (pushField P p hp y rfl (FiberComoment.along π₁ A y) x) = 0) →
    ∃ F : (x : X) → TangentSpace IX x,
      (∀ x, P.f x = p y → ContMDiffAt IX ((IX).prod IX) ∞ (fun t => (⟨t,F t⟩ : TX)) x) ∧
      FiberComoment.along P.f F (p y) = pushField P p hp y rfl (FiberComoment.along π₁ A y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A hs hv
  obtain ⟨U,e,hy,tr⟩ := P.locallyTrivial (p y)
  apply extend_in_chart P tr hy _ hv
  let i (z : Y) : C := (onFiber P p y rfl (RealFiber.equiv P tr hy z)).val
  have hi : ContMDiff IV IE ∞ i :=
    ((smooth P p hp).map_iff _).mpr ⟨contMDiff_const,RealFiber.smooth P tr hy⟩
  intro z
  have hd := ((smooth P p hp).right (i z)).contMDiffAt_tangentMap
    (X := ⟨i z,A (i z)⟩) (m := ∞) (by simp)
  exact (hd.comp (i z) (hs (i z) rfl)).comp z (hi z)

end NonlinearBKNMorphism.Subfibrations.Cartesian
