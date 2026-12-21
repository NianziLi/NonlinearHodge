import NonlinearBKNMorphism.Geometry.Subfibrations.PlotPrimitive
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianExactDomain

/-!
# Function coordinates for admissible fields in the Cartesian Hamiltonian bundle

The base map is only assumed smooth. All primitives on the given
trivialization are taken with the same anchor. No choice of local
frames, finite measure or constant-rank condition is involved.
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
local instance pushHamModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pushHamModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pushHamSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pushHamSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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



open Graphs Set
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)
    {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)

local notation "μ" => comoment P p m hp

include tr

omit [T2Space M] [SecondCountableTopology M] in
/-- The given bundle chart as a smoothly varying parametrization of
the pullback fibers. The choice away from the chart is unimportant. -/
theorem exists_fiber_plot (t₀ : M) :
    letI := atlas P p hp
    ∃ i : M × Y → C,
      ContMDiffOn ((IM).prod IV) IE ∞ i ((p ⁻¹' U) ×ˢ univ) ∧
      ∀ z (hz : p z ∈ U) w, i (z,w) =
        (onFiber P p z rfl (RealFiber.equiv P tr hz w)).val := by
  classical
  let _ := atlas P p hp
  let i (q : M × Y) : C :=
    if h : p q.1 ∈ U then (onFiber P p q.1 rfl (RealFiber.equiv P tr h q.2)).val
    else ⟨(t₀,(P.surjective (p t₀)).choose),(P.surjective (p t₀)).choose_spec.symm⟩
  have eq (z : M) (hz : p z ∈ U) (w : Y) :
      i (z,w) = (onFiber P p z rfl (RealFiber.equiv P tr hz w)).val := by
    simp [i,hz]
  refine ⟨i,?_,eq⟩
  intro q hq
  have ho : IsOpen ((p ⁻¹' U) ×ˢ (univ : Set Y)) :=
    (tr.open_base.preimage hp.continuous).prod isOpen_univ
  have hs : Subtype.val ∘ i =ᶠ[𝓝 q] (fun t => (t.1,e.symm (p t.1,t.2))) := by
    filter_upwards [ho.eventually_mem hq] with t ht
    change (i (t.1,t.2)).val = _
    rw [eq t.1 ht.1]
    rfl
  have ht : (p q.1,q.2) ∈ e.target := by
    rw [tr.target_eq]
    exact ⟨hq.1,trivial⟩
  have h₁ : ContMDiffAt ((IM).prod IV) IM ∞ Prod.fst q := contMDiffAt_fst
  have h₂ := (((trivialization_smooth tr).2.contMDiffAt
    (e.open_target.mem_nhds ht)).comp q (((hp _).comp q h₁).prodMk contMDiffAt_snd))
  apply ContMDiffAt.contMDiffWithinAt
  exact (smooth P p hp).mapAt (h₁.congr_of_eventuallyEq (hs.mono fun _ h => congrArg Prod.fst h))
    (h₂.congr_of_eventuallyEq (hs.mono fun _ h => congrArg Prod.snd h))

variable [PreconnectedSpace Y]

/-- It suffices to know exactness for the given family in a neighborhood
of the point. This does not require exactness for the whole domain. -/
theorem exists_push_potential_of_eventually (o : Y) (r y : M)
    (hy : y ∈ (chartAt D r).source) (hu : p y ∈ U) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    (μ).Admissible A r →
    (∀ᶠ z in 𝓝 y, pushField P p hp z rfl (FiberComoment.along π₁ A z) ∈
      exactDomain P g H (p z)) →
    ∃ a : Y × M → ℝ, ContMDiff ((IV).prod IM) IR ∞ a ∧ (∀ z, a (o,z) = 0) ∧
      ∀ᶠ z in 𝓝 y, ∃ hz : p z ∈ U, ∀ w,
        Global.D V ℝ (fun x => a (x,z)) w =
          (RealFiber.sliceOfTrivialization P g H tr hz).contraction
            (pushField P p hp z rfl (FiberComoment.along π₁ A z)) w := by
  classical
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A ha he
  let ξ := fun z => pushField P p hp z rfl (FiberComoment.along π₁ A z)
  let W := pullTwo E π₂ (connectionTwo g H)
  obtain ⟨T,hT,ho,hy'⟩ := mem_nhds_iff.mp (inter_mem
    ((chartAt D r).open_source.mem_nhds hy)
    (inter_mem ((tr.open_base.preimage hp.continuous).mem_nhds
      (show y ∈ p ⁻¹' U from hu)) he))
  have hU (z : M) (hz : z ∈ T) : p z ∈ U := (hT hz).2.1
  obtain ⟨i,hi,eq⟩ := exists_fiber_plot P p hp tr y
  have hi' := hi.mono (prod_mono (show T ⊆ p ⁻¹' U from fun _ hz => hU _ hz) Subset.rfl)
  have ha' (z : M) (hz : z ∈ T) (w : Y) : ContMDiffAt IE ((IE).prod IE) ∞
      (fun t => (⟨t,A t⟩ : TangentBundle IE C)) (i (z,w)) := by
    apply (ha _ _).1
    rw [eq z (hU z hz)]
    exact (hT hz).1
  have ex (z : M) : ∃ f : Y → ℝ, ∀ hz : z ∈ T,
      MDifferentiable IV IR f ∧ ∀ w, Global.D V ℝ f w =
        (RealFiber.sliceOfTrivialization P g H tr (hU z hz)).contraction (ξ z) w := by
    by_cases hz : z ∈ T
    · let G := RealFiber.sliceOfTrivialization P g H tr (hU z hz)
      obtain ⟨f,hf,h⟩ := exactDomain_pull (P := P) (g := g) (H := H) (s := p z)
        (ξ := ξ z) (hT hz).2.2 G.e G.smooth
      exact ⟨f,fun _ => ⟨hf,fun w => ContinuousLinearMap.ext (h w)⟩⟩
    · exact ⟨fun _ => 0,fun h => (hz h).elim⟩
  choose F hF using ex
  have hd (z : M) (hz : z ∈ T) (w : Y) (v : V) :
      Global.D V ℝ (F z) w v =
        -val W (i (z,w)) ![A (i (z,w)),Global.D V E (i ∘ Prod.mk z) w v] := by
    let G := RealFiber.sliceOfTrivialization P g H tr (hU z hz)
    have hg : G.incl = π₂ ∘ (i ∘ Prod.mk z) := by
      funext x
      change G.incl x = π₂ (i (z,x))
      rw [eq z (hU z hz)]
      rfl
    have hs : ContMDiffAt IV ((IM).prod IV) ∞ (Prod.mk z) w :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hj := ((hi'.contMDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show (z,w) ∈ T ×ˢ univ from ⟨hz,trivial⟩))).comp (f := Prod.mk z) w hs)
    have hd' : Global.D V (B × V) G.incl w v =
        Global.D E (B × V) π₂ (i (z,w)) (Global.D V E (i ∘ Prod.mk z) w v) := by
      rw [hg]
      exact DFunLike.congr_fun (mfderiv_comp w
        (((smooth P p hp).right _).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))) v
    have hw : ξ z (G.e w) = Global.D E (B × V) π₂ (i (z,w)) (A (i (z,w))) := by
      rw [eq z (hU z hz)]
      rfl
    rw [(hF z hz).2,SymplecticSlice.contraction_eval]
    change -val (connectionTwo g H) (G.incl w)
      ![ξ z (G.e w),Global.D V (B × V) G.incl w v] = _
    rw [hw,hd',hg]
    unfold W
    erw [val_pull]
    rfl
  obtain ⟨a,hs,ha₀,hf⟩ := extend_anchored_plot
    (SmoothTwo.pull (smooth P p hp).right (connectionTwo_smooth g H))
    ho i hi' ha' F (fun z hz => (hF z hz).1) hd o y hy'
  refine ⟨a,hs,ha₀,?_⟩
  filter_upwards [ho.eventually_mem hy',hf] with z hz h
  refine ⟨hU z hz,fun w => ?_⟩
  have hc : (fun x => a (x,z)) = F z - (fun _ => F z o) := funext h
  rw [hc,← (hF z hz).2 w]
  unfold Global.D
  rw [mfderiv_sub ((hF z hz).1 w) mdifferentiableAt_const,mfderiv_const]
  exact sub_zero (Global.D V ℝ (F z) w)

/-- In a domain consisting of Hamiltonians, every admissible family
admits smooth anchored function coordinates on each trivialization. -/
theorem exists_push_potential
    (hex : ∀ s, m.space s ≤ exactDomain P g H s) (o : Y) (r y : M)
    (hy : y ∈ (chartAt D r).source) (hu : p y ∈ U) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    (μ).Admissible A r →
    ∃ a : Y × M → ℝ, ContMDiff ((IV).prod IM) IR ∞ a ∧ (∀ z, a (o,z) = 0) ∧
      ∀ᶠ z in 𝓝 y, ∃ hz : p z ∈ U, ∀ w,
        Global.D V ℝ (fun x => a (x,z)) w =
          (RealFiber.sliceOfTrivialization P g H tr hz).contraction
            (pushField P p hp z rfl (FiberComoment.along π₁ A z)) w := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A ha
  apply exists_push_potential_of_eventually P p hp g H m tr o r y hy hu A ha
  filter_upwards [(chartAt D r).open_source.eventually_mem hy] with z hz
  let x := (P.surjective (p z)).choose
  let t : C := ⟨(z,x),(P.surjective (p z)).choose_spec.symm⟩
  exact hex (p z) ((ha t hz).2.2 _ rfl)

/-- The same coordinates as a plot in the full space of smooth real functions. -/
theorem exists_push_coordinates
    (hex : ∀ s, m.space s ≤ exactDomain P g H s) (o : Y) (r y : M)
    (hy : y ∈ (chartAt D r).source) (hu : p y ∈ U) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ A : (t : C) → TangentSpace IE t,
    (μ).Admissible A r →
    ∃ a : M → C^∞⟮IV,Y;IR,ℝ⟯, ContMDiff ((IV).prod IM) IR ∞ (fun q : Y × M => a q.2 q.1) ∧
      (∀ z, a z o = 0) ∧
      ∀ᶠ z in 𝓝 y, ∃ hz : p z ∈ U, ∀ w,
        Global.D V ℝ (a z) w =
          (RealFiber.sliceOfTrivialization P g H tr hz).contraction
            (pushField P p hp z rfl (FiberComoment.along π₁ A z)) w := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A ha
  obtain ⟨a,hs,h₀,h⟩ := exists_push_potential P p hp g H m tr hex o r y hy hu A ha
  exact ⟨fun z => ⟨fun w => a (w,z),hs.comp (contMDiff_id.prodMk contMDiff_const)⟩,hs,h₀,h⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
