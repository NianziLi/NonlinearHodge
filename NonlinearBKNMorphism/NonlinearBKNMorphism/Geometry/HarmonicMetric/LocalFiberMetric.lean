import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# A relative Kähler form from locally closed vertical pairings

A bilinear pairing on the vertical tangent bundle can be represented
by different pullbacks on different open sets. Their total mixed
coefficients need not agree on overlaps.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.RestrictedMetric
open private restrictSlots relativePair coefficient_eq cyclic from
  NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

open private reverse from NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)
  (Ω : Subfibrations.TwoForm (B × V) X)

local notation "E" => B × V


variable (α : Subfibrations.TwoForm V Y)

def LocalPull : Prop :=
  ∀ x : X, ∃ (U : Set X) (a : X → Y), IsOpen U ∧ x ∈ U ∧
    ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ a U ∧
    ∀ z ∈ U, ∀ (v w : verticalSpace B V P.f z),
      val Ω z ![v.val,w.val] = val α (a z) ![D E V a z v.val,D E V a z w.val]

variable (hα : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)
    (hΩ : LocalPull P Ω α)

include hα hc hΩ in
private theorem chart_local (q : RelativeChart P) (y : B × V) (hy : y ∈ q.c.target) :
    ∃ W : (B × V) → Coupling.TwoForm (B × V), ContDiffAt ℝ ∞ W y ∧ extDeriv W y = 0 ∧
      ∀ᶠ z in 𝓝 y, ∀ u v : V,
        W z ![(0,u),(0,v)] = plot Ω q.c.symm z ![(0,u),(0,v)] := by
  obtain ⟨U,a,ho,hx,ha,he⟩ := hΩ (q.c.symm y)
  let O := q.c.target ∩ q.c.symm ⁻¹' U
  have hO : IsOpen O := q.c.symm.isOpen_inter_preimage ho
  have hY : y ∈ O := ⟨hy,hx⟩
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (a ∘ q.c.symm) O :=
    ha.comp (q.inverse.mono Set.inter_subset_left) (fun _ h => h.2)
  have h := regularity_plot hα hO hs
  refine ⟨_,h.1.contDiffAt (hO.mem_nhds hY),h.2 hc y hY,?_⟩
  filter_upwards [hO.eventually_mem hY] with z hz u v
  have hd := mfderiv_comp z ((ha.contMDiffAt (ho.mem_nhds hz.2)).mdifferentiableAt
    (by simp)) (q.idiff z hz.1)
  let t (b : V) : verticalSpace B V P.f (q.c.symm z) :=
    ⟨D E E q.c.symm z (0,b), q.vertical z hz.1 b⟩
  rw [plot_eval,plot_eval]
  unfold D
  rw [hd]
  exact (he _ hz.2 (t u) (t v)).symm

include hα hc hΩ in
private theorem local_regular (q : RelativeChart P) :
    SmoothProductCoefficients P (relativePair P Ω) q.U q.e q.a q.b
      (fun y => restrictSlots (B := B) (V := V) (plot Ω q.c.symm y)) := by
  intro x hu ha hb
  have he : x ∈ q.e.source := by rw [q.tr.source_eq]; exact hu
  have hx : x ∈ q.c.source :=
    ⟨he,(q.tr.over_base _ he).symm ▸ ha,hb⟩
  obtain ⟨W,hw,_,heq⟩ := chart_local P Ω α hα hc hΩ q _ (q.c.map_source hx)
  dsimp only
  rw [← q.read x hx]
  have hL : ContDiff ℝ ∞ (restrictSlots (B := B) (V := V)) := ContinuousLinearMap.contDiff _
  refine ⟨(hL.contDiffAt.comp _ hw).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [heq] with z hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact (hz u v).symm
  intro u v
  have hr (t : verticalSpace B V P.f x) :
      D E E q.c.symm (q.c x) (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x t.val) = t.val := by
    have h : (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x t.val) =
        D E E q.c x t.val := by
      refine Prod.ext ?_ (q.snd x hx t.val).symm
      exact ((q.fst x hx t.val).trans ((congrArg (D B B (chartAt B q.a) (P.f x))
        (show D E B P.f x t.val = 0 from t.property)).trans (map_zero _))).symm
    rw [h]
    exact reverse hx (q.fd x hx) (q.idiff _ (q.c.map_source hx)) t.val
  change val Ω x ![u.val,v.val] = plot Ω q.c.symm (q.c x)
    ![(0,D E V (fun z => (chartAt V q.b) (q.e z).2) x u.val),
      (0,D E V (fun z => (chartAt V q.b) (q.e z).2) x v.val)]
  erw [plot_eval,hr u,hr v,q.c.left_inv hx]

private def localForm (hα : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)
    (hΩ : LocalPull P Ω α)
    (ht : ∀ x (v w : verticalSpace B V P.f x),
      val Ω x ![(P.J x v).val,(P.J x w).val] = val Ω x ![v.val,w.val]) :
    SmoothRelativeOneOneForm P where
  form := relativePair P Ω
  alternating x r := bilinear_isAlt (val Ω x) r.val
  invariant := ht
  smooth U e h a b := ⟨_,local_regular P Ω α hα hc hΩ ⟨U,e,h,a,b⟩⟩


/-- The induced coefficients are smooth for every smooth product
trivialization and are closed on every actual fiber. -/
def localFiberMetric (hα : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)
    (hΩ : LocalPull P Ω α)
    (ht : ∀ x (v w : verticalSpace B V P.f x),
      val Ω x ![(P.J x v).val,(P.J x w).val] = val Ω x ![v.val,w.val])
    (hp : ∀ x (v : verticalSpace B V P.f x), v ≠ 0 →
      0 < val Ω x ![v.val,(P.J x v).val]) :
    FiberwiseKahlerMetric P where
  omegaRel := localForm P Ω α hα hc hΩ ht
  kahler := by
    intro s x
    refine ⟨hp x.val,?_⟩
    intro U e tr hs a b ha hb A hA
    let q : RelativeChart P := ⟨U,e,tr,a,b⟩
    have hx : x.val ∈ e.source := by
      rw [tr.source_eq, Set.mem_preimage,x.property]
      exact hs
    have hx' : x.val ∈ q.c.source := by
      have h : (e x.val).1 ∈ (chartAt B a).source := by
        rw [tr.over_base _ hx,x.property]
        exact ha
      exact ⟨hx,h,hb⟩
    have hs' : P.f x.val ∈ U := by rw [x.property]; exact hs
    have he := (hA x.val hs' (q.maps _ hx') hb).1
    rw [x.property] at he
    let z := ((chartAt B a) s,(chartAt V b) (e x.val).2)
    have hz : z ∈ q.c.target := by
      have h := q.c.map_source hx'
      rw [q.read _ hx',x.property] at h
      exact h
    obtain ⟨W,hw,hd,heq⟩ := chart_local P Ω α hα hc hΩ q z hz
    apply cyclic (hw.differentiableAt (by simp)) hd he
    filter_upwards [heq,q.c.open_target.eventually_mem hz] with y hy hy' u v
    exact (hy _ _).trans (coefficient_eq P Ω q hA y hy' u v)

end NonlinearBKNMorphism.Subfibrations.RestrictedMetric
