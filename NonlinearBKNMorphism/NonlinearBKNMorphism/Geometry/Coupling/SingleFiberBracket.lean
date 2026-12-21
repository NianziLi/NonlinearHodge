import NonlinearBKNMorphism.Geometry.Coupling.EquivariantMoment

/-!
# The bracket identity on an individual fiber

The two Hamiltonian fields are given only on the chosen fiber. Their
extension to families of Hamiltonians is not assumed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.SymplecticSlice

open Bochner MetricTensor Subfibrations VectorField MeasureTheory Filter Bundle
open scoped Manifold ContDiff Topology

universe u v w z

variable {V : Type u} {Y : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]

local notation "I" => 𝓘(ℝ,V)
local notation "TT" => TangentBundle 𝓘(ℝ,V) Y

private theorem local_field (x : Y) (v : V) :
    ∃ T : (y : Y) → TangentSpace I y, T x = v ∧
      ContMDiffAt I ((I).prod I) ∞ (fun y => (⟨y,T y⟩ : TT)) x := by
  let c := chartAt V x
  have hx : x ∈ c.source := mem_chart_source _ _
  let u := D V V c x v
  let w : (y : Y) → TangentSpace I y := fun y => D V V c.symm (c y) u
  have hf : ContMDiffOn I I ∞ c c.source := contMDiffOn_chart
  have hb : ContMDiffOn I I ∞ c.symm c.target := contMDiffOn_chart_symm
  refine ⟨w,chartInverse_forward c hf hb x hx v,?_⟩
  have ha := hf.contMDiffAt (c.open_source.mem_nhds hx)
  have hi := hb.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hq : ContMDiffAt I ((I).prod I) ∞
      (fun y => (⟨c y,u⟩ : TangentBundle I V)) x := by
    refine contMDiffAt_totalSpace_iff.mpr ⟨ha,?_⟩
    simpa only [trivializationAt_model_space_apply] using!
      (contMDiffAt_const (c := u) : ContMDiffAt I I ∞ (fun _ => u) x)
  apply ((hi.contMDiffAt_tangentMap (X := ⟨c x,u⟩) (m := ∞) (by simp)).comp x
    hq).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hx] with y hy
  exact congrArg (fun z => (⟨z,w y⟩ : TT)) (c.left_inv hy).symm

variable {B : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}
    (F : SymplecticSlice V Y f s W)

def push (T : (y : Y) → TangentSpace I y) (x : {x : X // f x = s}) : B × V :=
  D V (B × V) F.incl (F.e.symm x) (T (F.e.symm x))

def Hamiltonian (T : (y : Y) → TangentSpace I y) : Prop :=
  ContMDiff I ((I).prod I) ∞ (fun y => (⟨y,T y⟩ : TT)) ∧
    ∃ h : Y → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ h ∧
      ∀ y v, D V ℝ h y v = -val F.omega y ![T y,v]

variable [FiniteDimensional ℝ V]

omit [ChartedSpace B S] [TopologicalSpace S] in
theorem contraction_push (T : (y : Y) → TangentSpace I y) (y : Y) (v : V) :
    F.contraction (F.push T) y v = -val F.omega y ![T y,v] := by
  erw [contraction_eval,push,Equiv.symm_apply_apply,omega,val_pull]

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y]
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    {T U : (y : Y) → TangentSpace 𝓘(ℝ,V) y}

include hf in
theorem push_mem (hT : F.Hamiltonian T) : F.push T ∈ F.hamiltonians := by
  obtain ⟨_,h,hh,he⟩ := hT
  refine (F.mem_hamiltonians _).mpr ⟨?_,h,hh.mdifferentiable (by simp),?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := F.e.surjective x
    rw [push,Equiv.symm_apply_apply]
    exact F.vertical hf y _
  intro y
  ext v
  rw [he,contraction_push]

variable [ConnectedSpace Y] [T2Space Y]

include hf in
theorem equivariant (hs : SmoothTwo F.omega) (hc : ClosedTwo F.omega)
    (hT : F.Hamiltonian T) (hU : F.Hamiltonian U) :
    ∃ h : F.push (mlieBracket I T U) ∈ F.hamiltonians,
      ∀ y, F.moment ⟨_,h⟩ y = val F.omega y ![T y,U y] := by
  obtain ⟨t,h,hh,dh⟩ := hT
  obtain ⟨u,g,hg,dg⟩ := hU
  let A := mlieBracket I T U
  let a := fun y => D V ℝ g y (T y)
  have ha : ContMDiff I 𝓘(ℝ,ℝ) ∞ a :=
    fun y => smooth_action_at (T := T) (hg y) (t y)
  let p := fun _ : Y => (0 : ℝ)
  have hp : ContMDiff I 𝓘(ℝ,ℝ) ∞ p := contMDiff_const
  have hz (y : Y) (v : V) : D V ℝ p y v = 0 := by
    unfold p D
    rw [mfderiv_const]
    rfl
  have hm : Graphs.MixedClosed V ℝ p F.omega := by
    intro q R hR hq y hy v w z _ _
    rw [(smooth_closed_plot hs hc hR hq).2 y hy]
    rfl
  have d (y : Y) (v : V) : D V ℝ a y v = -val F.omega y ![A y,v] := by
    have hd : ∀ᶠ z in 𝓝 y, D V ℝ (chartAt ℝ (0 : ℝ) ∘ p) z (T z) = 0 := by
      filter_upwards with z
      unfold D
      rw [show chartAt ℝ (0 : ℝ) ∘ p = fun _ => chartAt ℝ (0 : ℝ) 0 from rfl,
        mfderiv_const]
      rfl
    refine (hamiltonian_bracket (H := T) (Y := U) hp hs hm (mem_chart_source ℝ (0 : ℝ))
      (t y) (u y) hd (Eventually.of_forall fun z => hz z _) (hh y) (hg y)
      (Eventually.of_forall fun z w _ => dh z w)
      (Eventually.of_forall fun z w _ => dg z w) ?_).2 v (hz y v)
    intro w _
    obtain ⟨R,hr,hr'⟩ := local_field y w
    exact ⟨R,hr,hr',Eventually.of_forall fun z => hz z _⟩
  have hA : F.push A ∈ F.hamiltonians := by
    refine (F.mem_hamiltonians _).mpr ⟨?_,a,ha.mdifferentiable (by simp),?_⟩
    · intro x
      obtain ⟨y,rfl⟩ := F.e.surjective x
      rw [push,Equiv.symm_apply_apply]
      exact F.vertical hf y _
    intro y
    ext v
    exact (d y v).trans (F.contraction_push A y v).symm
  have hi := real_hamiltonian_stokes F.metric F.omega (Module.finrank ℝ V / 2)
    hs hc F.skew_density (T := fun y => T y) hg hh dh
  have hn : IsNormalizedPrimitive F.measure (F.contraction (F.push A)) a := by
    refine ⟨ha.mdifferentiable (by simp),?_,hi.1,hi.2⟩
    intro y
    ext v
    exact (d y v).trans (F.contraction_push A y v).symm
  have := F.finite
  have := F.measure_ne
  refine ⟨hA,fun y => (congrFun ((F.moment_normalized ⟨_,hA⟩).unique hn) y).trans ?_⟩
  exact (dg y (T y)).trans ((congrArg Neg.neg (swap_two _ _ _)).trans (neg_neg _))

end NonlinearBKNMorphism.Coupling.Global.SymplecticSlice
