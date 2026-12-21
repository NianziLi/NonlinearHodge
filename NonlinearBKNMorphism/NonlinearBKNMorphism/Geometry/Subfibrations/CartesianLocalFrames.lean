import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.FiniteSamples

/-!
# From original local frames to smooth pullback coefficients

A frame of the domain consists of sections of the original bundle.
Independence is required only on the whole central fiber. Finitely
many local sections through points of that fiber give a moving
injective system, so its coefficients on the new base are smooth.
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
local instance lcfrModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance lcfrModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance lcfrSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance lcfrSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs VectorField GeometricData Bundle TangentBundle

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X] in
private theorem read_smooth {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold 𝓘(ℝ,G) ∞ N]
    {x : N} {a : N → X} {c : X → B × V}
    {U : (z : N) → TangentSpace 𝓘(ℝ,G) z}
    (ha : ContMDiffAt 𝓘(ℝ,G) IX ∞ a x) (hc : ContMDiffAt IX IX ∞ c (a x))
    (hu : ContMDiffAt 𝓘(ℝ,G) (ModelWithCorners.tangent 𝓘(ℝ,G)) ∞
      (fun z => (⟨z,U z⟩ : TangentBundle 𝓘(ℝ,G) N)) x) :
    ContMDiffAt 𝓘(ℝ,G) IX ∞
      (fun z => realD (B × V) (B × V) c (a z) (realD G (B × V) a z (U z))) x := by
  have h := ha.contMDiffAt_tangentMap (X := ⟨x,U x⟩) (m := ∞) (by simp)
  have d := hc.contMDiffAt_tangentMap (X := ⟨a x,realD G (B × V) a x (U x)⟩) (m := ∞)
    (by simp)
  have k := d.comp x (h.comp x hu)
  simpa only [trivializationAt_model_space_apply] using!
    (contMDiffAt_totalSpace_iff.mp k).2

variable (m : FiberComoment B V P.f)

/-- A finite frame of the original domain around each point. The
fields need only span nearby fibers and separate coefficients on
the central one. -/
def HasLocalFrames : Prop :=
  ∀ s : S, ∃ n : ℕ, ∃ F : (x : X) → (Fin n → ℝ) →ₗ[ℝ] TangentSpace IX x,
    (∀ w, m.Admissible (fun x => F x w) s) ∧
    (∀ w, (∀ x : {x : X // P.f x = s}, F x.val w = 0) → w = 0) ∧
    ∀ᶠ z in 𝓝 s, ∀ W ∈ m.space z, ∃ w,
      ∀ x : {x : X // P.f x = z}, F x.val w = W x

local notation "μ" => comoment P p m hp

theorem generated_of_frames (h : HasLocalFrames P m) :
    LocallyGenerated P p hp m := by
  classical
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha y hy
  let s := p y
  obtain ⟨n,F,hF,hi,hs⟩ := h s
  have h₀ : ∀ᶠ z in 𝓝 y, ∃ w, ∀ t : C, π₁ t = z →
      realD E (B × V) π₂ t (A t) = F t.val.2 w := by
    filter_upwards [(chartAt D r).open_source.eventually_mem hy,
      (hp y).continuousAt.eventually hs] with z hz hg
    obtain ⟨x,hx⟩ := (Q).surjective z
    change π₁ x = z at hx
    have hm : FiberComoment.along π₁ A z ∈ (μ).space z := by
      rw [← hx]
      exact (ha x (by rwa [hx])).2
    obtain ⟨w,hw⟩ := hg _ (hm.2 _ rfl)
    refine ⟨w,?_⟩
    intro t ht
    let a : {x : X // P.f x = p z} := ⟨t.val.2,t.property.symm.trans (congrArg p ht)⟩
    have e : (onFiber P p z rfl a).val = t := Subtype.ext (Prod.ext ht.symm rfl)
    have k : F t.val.2 w = realD E (B × V) π₂ (onFiber P p z rfl a).val
        (A (onFiber P p z rfl a).val) := hw a
    rw [e] at k
    exact k.symm
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (fun z => show ∃ w : Fin n → ℝ,
    (∃ w, ∀ t : C, π₁ t = z → realD E (B × V) π₂ t (A t) = F t.val.2 w) →
      (∀ t : C, π₁ t = z → realD E (B × V) π₂ t (A t) = F t.val.2 w) from by
      by_cases h : ∃ w, ∀ t : C, π₁ t = z → realD E (B × V) π₂ t (A t) = F t.val.2 w
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨0,fun h' => (h h').elim⟩)
  have e : ∀ᶠ z in 𝓝 y, ∀ t : C, π₁ t = z →
      realD E (B × V) π₂ t (A t) = F t.val.2 (v z) := h₀.mono hv
  refine ⟨⟨n,F,hF,v,?_,e⟩⟩
  let I := {x : X // P.f x = s}
  let t (x : I) : C := (onFiber P p y rfl x).val
  have sections (x : I) : ∃ l : M → C, l y = t x ∧ ContMDiffAt IM IE ∞ l y ∧
      ∀ᶠ z in 𝓝 y, π₁ (l z) = z := by
    obtain ⟨d,hd⟩ := bundle_coordinates Q y ⟨t x,rfl⟩
    obtain ⟨z,hz,he⟩ := hd.self_of_nhds
    exact ⟨d.c.lift z,he,(d.c.smooth_lift z hz).contMDiffAt (d.c.baseOpen.mem_nhds d.c.mem),
      (d.c.baseOpen.eventually_mem d.c.mem).mono (fun _ h => d.c.right_lift z hz h)⟩
  choose l hl hd hp' using sections
  let c (x : I) := chartAt (B × V) x.val
  let a (x : I) := π₂ ∘ l x
  let R (x : I) (z : M) : (Fin n → ℝ) →ₗ[ℝ] B × V :=
    (realD (B × V) (B × V) (c x) (a x z)).toLinearMap.comp (F (a x z))
  have ax (x : I) : a x y = x.val := by unfold a; rw [Function.comp_apply,hl]; rfl
  have hchart (x : I) : ContMDiffAt IX IX ∞ (c x) (a x y) := by
    rw [ax]
    exact contMDiffOn_chart.contMDiffAt ((c x).open_source.mem_nhds (mem_chart_source _ _))
  apply smooth_of_samples R
  · intro w hw
    apply hi
    intro x
    have z := hw x
    change realD (B × V) (B × V) (c x) (a x y) (F (a x y) w) = 0 at z
    rw [ax] at z
    exact (show realD (B × V) (B × V) (c x) x.val (F x.val w) = F x.val w
      from Associated.chart_self _ _).symm.trans z
  · intro x w
    have z : P.f (a x y) ∈ (chartAt B s).source := by rw [ax,x.property]; exact mem_chart_source _ _
    have k := (hF w _ z).1
    have b := (hchart x).contMDiffAt_tangentMap (X := ⟨a x y,F (a x y) w⟩) (m := ∞) (by simp)
    have j := b.comp (a x y) k
    have j' : ContMDiffAt IX IX ∞ (fun u => realD (B × V) (B × V) (c x) u (F u w))
        (a x y) := by
      simpa only [trivializationAt_model_space_apply] using!
        (contMDiffAt_totalSpace_iff.mp j).2
    exact j'.comp y (((smooth P p hp).right _).comp y (hd x))
  · intro x
    have z : π₁ (l x y) ∈ (chartAt D r).source := by rw [hl]; exact hy
    have k := read_smooth (U := A) (a := π₂) (x := l x y) ((smooth P p hp).right _)
      (hchart x) (ha _ z).1
    apply (k.comp y (hd x)).congr_of_eventuallyEq
    filter_upwards [e,hp' x] with z he hz
    exact congrArg (realD (B × V) (B × V) (c x) (a x z)) (he _ hz).symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
