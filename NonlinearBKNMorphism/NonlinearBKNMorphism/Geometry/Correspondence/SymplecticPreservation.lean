import NonlinearBKNMorphism.Geometry.Correspondence.MixedBalance
import NonlinearBKNMorphism.Geometry.Correspondence.MixedLift

/-!
# From preservation of the relative form to mixed closedness

The real lift acts on fiber forms by the relative Lie derivative.
Computing it on two constant vertical vectors suffices. We use the
fiberwise Kähler equation for the three vertical arguments and
Cartan's formula for a horizontal lift and two vertical arguments.
The resulting statement holds in arbitrary smooth plots.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Coupling.Global Sections Bochner Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

section

variable {E T R M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace R N]

private theorem reverse {c : OpenPartialHomeomorph M E} {x : M} (hx : x ∈ c.source)
    (hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c x)
    (hi : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x)) (u : E) :
    D E E c.symm (c x) (D E E c x u) = u := by
  have hl : c.symm ∘ c =ᶠ[𝓝 x] id :=
    (c.open_source.eventually_mem hx).mono fun _ ht => c.left_inv ht
  have he := hl.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp x hi hc, mfderiv_id] at he
  exact DFunLike.congr_fun he u

private theorem deriv_comp {p : T → M} {q : M → N} {x : T}
    (hq : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,R) q (p x))
    (hp : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) p x) (u : T) :
    D T R (q ∘ p) x u = D E R q (p x) (D T E p x u) :=
  DFunLike.congr_fun (mfderiv_comp x hq hp) u

private theorem fderiv_comp_plot {p : T → M} {q : M → R} {x : T}
    (hq : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,R) q (p x))
    (hp : MDifferentiableAt 𝓘(ℝ,T) 𝓘(ℝ,E) p x) (u : T) :
    fderiv ℝ (q ∘ p) x u = D E R q (p x) (D T E p x u) := by
  have h := mfderiv_comp x hq hp
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h u

end

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "Iₑ" => 𝓘(ℝ, B × V)

/-- The product charts used in the definition of a fiberwise Kähler metric. -/
structure RelativeChart (P : ComplexFiberBundleOver B V X S Y) where
  U : Set S
  e : OpenPartialHomeomorph X (S × Y)
  tr : SmoothTrivialization (B := B) (V := V) P.f U e
  a : S
  b : Y

namespace RelativeChart

variable (q : RelativeChart P)

def c : OpenPartialHomeomorph X E :=
  q.e.trans ((chartAt B q.a).prod (chartAt V q.b))

theorem cover (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    ∃ q : RelativeChart P, x ∈ q.c.source := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial (P.f x)
  have he : x ∈ e.source := by rw [tr.source_eq]; exact hs
  exact ⟨⟨U,e,tr,(e x).1,(e x).2⟩,he,mem_chart_source B _,mem_chart_source V _⟩

theorem forward : ContMDiffOn Iₑ Iₑ ∞ q.c q.c.source :=
  (q.tr.forward_smooth q.a q.b).mono (fun _ h => ⟨h.1,h.2.1,h.2.2⟩)

theorem inverse : ContMDiffOn Iₑ Iₑ ∞ q.c.symm q.c.target :=
  (q.tr.inverse_smooth q.a q.b).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

theorem fd (x : X) (hx : x ∈ q.c.source) : MDifferentiableAt Iₑ Iₑ q.c x :=
  (q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

theorem idiff (y : E) (hy : y ∈ q.c.target) : MDifferentiableAt Iₑ Iₑ q.c.symm y :=
  (q.inverse.contMDiffAt (q.c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)

theorem maps (x : X) (hx : x ∈ q.c.source) :
    P.f x ∈ (chartAt B q.a).source := by
  rw [← q.tr.over_base _ hx.1]
  exact hx.2.1

theorem read (x : X) (hx : x ∈ q.c.source) :
    q.c x = ((chartAt B q.a) (P.f x), (chartAt V q.b) (q.e x).2) :=
  Prod.ext (congrArg (chartAt B q.a) (q.tr.over_base x hx.1)) rfl

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem fst (x : X) (hx : x ∈ q.c.source) (u : E) :
    (D E E q.c x u).1 = D B B (chartAt B q.a) (P.f x) (D E B P.f x u) := by
  let π := ContinuousLinearMap.fst ℝ B V
  have eq : π ∘ q.c =ᶠ[𝓝 x] (chartAt B q.a) ∘ P.f :=
    (q.c.open_source.eventually_mem hx).mono fun y hy => congrArg Prod.fst (q.read y hy)
  have he := eq.mfderiv_eq (I := Iₑ) (I' := 𝓘(ℝ,B))
  have hh : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B q.a) (chartAt B q.a).source := contMDiffOn_chart
  have h := hh.contMDiffAt
    ((chartAt B q.a).open_source.mem_nhds (q.maps x hx))
  rw [mfderiv_comp _ π.differentiableAt.mdifferentiableAt (q.fd x hx),
    mfderiv_eq_fderiv, π.fderiv, mfderiv_comp _ (h.mdifferentiableAt (by simp))
      (P.smooth.mdifferentiable (by decide) x)] at he
  exact DFunLike.congr_fun he u

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem snd (x : X) (hx : x ∈ q.c.source) (u : E) :
    (D E E q.c x u).2 =
      D E V (fun t : X => (chartAt V q.b) (q.e t).2) x u := by
  let π := ContinuousLinearMap.snd ℝ B V
  have he := mfderiv_comp x π.differentiableAt.mdifferentiableAt (q.fd x hx)
  rw [mfderiv_eq_fderiv, π.fderiv] at he
  exact (DFunLike.congr_fun he u).symm

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem direct (y : E) (hy : y ∈ q.c.target) (u : E) :
    D E E q.c (q.c.symm y) (D E E q.c.symm y u) = u := by
  have he : q.c ∘ q.c.symm =ᶠ[𝓝 y] id :=
    (q.c.open_target.eventually_mem hy).mono fun _ ht => q.c.right_inv ht
  have hd := he.mfderiv_eq (I := Iₑ) (I' := Iₑ)
  rw [mfderiv_comp _ (q.fd _ (q.c.map_target hy)) (q.idiff _ hy), mfderiv_id] at hd
  exact DFunLike.congr_fun hd u

theorem vertical (y : E) (hy : y ∈ q.c.target) (v : V) :
    D E B P.f (q.c.symm y) (D E E q.c.symm y (0,v)) = 0 := by
  let k := chartAt B q.a
  have hx := q.c.map_target hy
  have hs := q.maps _ hx
  have kf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k k.source := contMDiffOn_chart
  have ki : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k.symm k.target := contMDiffOn_chart_symm
  have hk : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k (P.f (q.c.symm y)) :=
    (kf.contMDiffAt (k.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k.symm (k (P.f (q.c.symm y))) :=
    (ki.contMDiffAt
      (k.open_target.mem_nhds (k.map_source hs))).mdifferentiableAt (by simp)
  rw [← reverse hs hk hi (D E B P.f (q.c.symm y) (D E E q.c.symm y (0,v))), ← q.fst _ hx, q.direct _ hy]
  exact map_zero _

/-- In product coordinates, lift the constant base direction by removing
the vertical component from the vector (b,0). -/
def lifted (H : RealConnection B V P.f) (r : B) (y : E) : E :=
  D E E q.c (q.c.symm y) (H.lift (q.c.symm y)
    (D E B P.f (q.c.symm y) (D E E q.c.symm y (r,0))))

theorem projected (H : RealConnection B V P.f) (y : E) (hy : y ∈ q.c.target) (r : B) :
    (q.lifted H r y).1 = r := by
  have h (t : B) : D E B P.f (q.c.symm y) (H.lift (q.c.symm y) t) = t :=
    H.right _ _
  erw [lifted, q.fst _ (q.c.map_target hy), h, ← q.fst _ (q.c.map_target hy), q.direct _ hy]

def Represents (g : FiberwiseKahlerMetric P) (A : E → V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  SmoothProductCoefficients P g.omegaRel.form q.U q.e q.a q.b A

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem coefficients {g : FiberwiseKahlerMetric P} {A : E → V →L[ℝ] V →L[ℝ] ℝ}
    (ha : q.Represents g A) (x : X) (hx : x ∈ q.c.source) :
    ContDiffAt ℝ ∞ A (q.c x) ∧ ∀ v w : verticalSpace B V P.f x,
      g.omegaRel.form x v w = A (q.c x) (D E E q.c x v.val).2 (D E E q.c x w.val).2 := by
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  have h := ha x hs (q.maps x hx) hx.2.2
  dsimp only at h
  rw [← q.read x hx] at h
  exact ⟨h.1, fun v w => by erw [q.snd x hx v.val, q.snd x hx w.val]; exact h.2 v w⟩

end RelativeChart

/-- Infinitesimal preservation of the given fiber form by the real
connection, written in the same coordinates as its Kähler condition.
All differentiability statements are supplied by the connection and
the fiber metric themselves. -/
def PreservesFiberForm (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) : Prop :=
  ∀ (q : RelativeChart P) (A : E → V →L[ℝ] V →L[ℝ] ℝ), q.Represents g A →
    ∀ y ∈ q.c.target, ∀ r v w,
      fderiv ℝ A y (q.lifted H r y) v w +
        A y (fderiv ℝ (q.lifted H r) y (0,v)).2 w +
        A y v (fderiv ℝ (q.lifted H r) y (0,w)).2 = 0

variable [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ B]
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {Ω : Subfibrations.TwoForm (B × V) X}
    (pres : PreservesFiberForm g H)
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (smooth : Subfibrations.SmoothTwo Ω)

namespace PreservesFiberForm

include pres ind smooth in
theorem chart (q : RelativeChart P) (x : X) (hx : x ∈ q.c.source)
    (u : E) (v w : V) :
    extDeriv (plot Ω q.c.symm) (q.c x) ![u,(0,v),(0,w)] = 0 := by
  obtain ⟨A,hA⟩ := g.omegaRel.smooth q.U q.e q.tr q.a q.b
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  have hx' := q.c.map_source hx
  have hω := (regularity_plot smooth q.c.open_target q.inverse).1.contDiffAt
    (q.c.open_target.mem_nhds hx')
  refine mixed_cartan (q.c x) (plot Ω q.c.symm) A (q.lifted H)
    (hω.differentiableAt (by simp))
    ((q.coefficients hA x hx).1.differentiableAt (by simp))
    (fun r => H.mixed_lift_differentiable q.c q.forward q.inverse _ hx' (r,0))
    ?_ ?_ ?_ ?_ (pres q A hA _ hx') u v w
  · filter_upwards [q.c.open_target.mem_nhds hx'] with y hy
    intro a b
    let vert (z : V) : verticalSpace B V P.f (q.c.symm y) :=
      ⟨D E E q.c.symm y (0,z), q.vertical y hy z⟩
    have e := (ind.restricts _ (vert a) (vert b)).trans
      ((q.coefficients hA _ (q.c.map_target hy)).2 (vert a) (vert b))
    change val Ω (q.c.symm y) ![D E E q.c.symm y (0,a),D E E q.c.symm y (0,b)] =
      A (q.c (q.c.symm y)) (D E E q.c (q.c.symm y) (D E E q.c.symm y (0,a))).2
        (D E E q.c (q.c.symm y) (D E E q.c.symm y (0,b))).2 at e
    rw [q.c.right_inv hy, q.direct y hy, q.direct y hy] at e
    rw [plot_eval]
    exact e
  · filter_upwards [q.c.open_target.mem_nhds hx'] with y hy
    intro r a
    let t := D E B P.f (q.c.symm y) (D E E q.c.symm y (r,0))
    have he : D E E q.c.symm y (q.lifted H r y) = H.lift (q.c.symm y) t := by
      have h := reverse (q.c.map_target hy) (q.fd _ (q.c.map_target hy))
        (q.idiff _ (q.c.map_source (q.c.map_target hy))) (H.lift (q.c.symm y) t)
      rw [q.c.right_inv hy] at h
      exact h
    rw [plot_eval, he]
    exact ind.orthogonal _ t ⟨_,q.vertical y hy a⟩
  · filter_upwards [q.c.open_target.mem_nhds hx'] with y hy
    exact q.projected H y hy
  · rw [q.read x hx]
    exact ((g.kahler (P.f x) ⟨x,rfl⟩).2 q.U q.e q.tr hs q.a q.b
      (q.maps x hx) hx.2.2 A hA).2

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

include pres ind smooth in
/-- Two vertical arguments suffice for the graph Liouville calculation.
The first argument is unrestricted. The parametrization can have a
different dimension from the total space, as on the target of a morphism. -/
theorem mixed_closed : MixedClosed C B P.f Ω := by
  intro p U ho hp t ht u v w hv hw
  obtain ⟨q,hx⟩ := RelativeChart.cover P (p t)
  let r := q.c ∘ p
  have hr : ContDiffAt ℝ ∞ r t := contMDiffAt_iff_contDiffAt.mp
    ((q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)).comp t
      (hp.contMDiffAt (ho.mem_nhds ht)))
  have hd := (hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp)
  have vert (a : C) (ha : D C B (P.f ∘ p) t a = 0) : (fderiv ℝ r t a).1 = 0 := by
    rw [deriv_comp (P.smooth.mdifferentiable (by decide) _) hd] at ha
    unfold r
    rw [fderiv_comp_plot (q.fd _ hx) hd, q.fst _ hx, ha, map_zero]
  have eq : plot Ω p =ᶠ[𝓝 t] (fun y =>
      (plot Ω q.c.symm (r y)).compContinuousLinearMap (fderiv ℝ r y)) := by
    filter_upwards [ho.mem_nhds ht, hd.continuousAt.preimage_mem_nhds
      (q.c.open_source.mem_nhds hx)] with y hy hy'
    have hdy := (hp.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
    ext a
    change val Ω (p y) (D C E p y ∘ a) = val Ω (q.c.symm (q.c (p y)))
      (D E E q.c.symm (q.c (p y)) ∘ fderiv ℝ r y ∘ a)
    rw [q.c.left_inv hy']
    congr 1
    funext j
    simp only [Function.comp_apply, r, fderiv_comp_plot (q.fd _ hy') hdy]
    exact (reverse hy' (q.fd _ hy') (q.idiff _ (q.c.map_source hy')) _).symm
  have hreg : DifferentiableAt ℝ (plot Ω q.c.symm) (r t) :=
    ((regularity_plot smooth q.c.open_target q.inverse).1.contDiffAt
      (q.c.open_target.mem_nhds (q.c.map_source hx))).differentiableAt (by simp)
  rw [eq.extDeriv_eq, extDeriv_pullback hreg hr (by simp)]
  have hvec : fderiv ℝ r t ∘ ![u,v,w] =
      ![fderiv ℝ r t u, (0,(fderiv ℝ r t v).2), (0,(fderiv ℝ r t w).2)] := by
    funext j
    fin_cases j
    · rfl
    · exact Prod.ext (vert v hv) rfl
    · exact Prod.ext (vert w hw) rfl
  change extDeriv (plot Ω q.c.symm) (r t) (fderiv ℝ r t ∘ ![u,v,w]) = 0
  rw [hvec]
  exact pres.chart ind smooth q (p t) hx _ _ _

end PreservesFiberForm

end NonlinearBKNMorphism.Graphs.Hamiltonian
