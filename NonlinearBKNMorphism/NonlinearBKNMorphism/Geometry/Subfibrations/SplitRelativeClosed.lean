import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

/-!
# Closedness on immersed fibers

The fiberwise Kähler condition determines the restriction of the
exterior derivative to triples of vertical vectors. No preservation
condition on a horizontal connection is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Coupling.Global Sections Bochner Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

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

open private reverse fderiv_comp_plot from
  NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

variable [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ B]
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (smooth : Subfibrations.SmoothTwo Ω)


include ind smooth

private theorem vertical_chart (q : RelativeChart P) (x : X) (hx : x ∈ q.c.source)
    (u v w : V) :
    extDeriv (plot Ω q.c.symm) (q.c x) ![(0,u),(0,v),(0,w)] = 0 := by
  obtain ⟨A,hA⟩ := g.omegaRel.smooth q.U q.e q.tr q.a q.b
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  have hx' := q.c.map_source hx
  have hω := (regularity_plot smooth q.c.open_target q.inverse).1.contDiffAt
    (q.c.open_target.mem_nhds hx')
  refine vertical_cartan (q.c x) (plot Ω q.c.symm) A
    (hω.differentiableAt (by simp))
    ((q.coefficients hA x hx).1.differentiableAt (by simp))
    ?_ ?_ u v w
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
  · rw [q.read x hx]
    exact ((g.kahler (P.f x) ⟨x,rfl⟩).2 q.U q.e q.tr hs q.a q.b
      (q.maps x hx) hx.2.2 A hA).2

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]


private theorem vertical_plot {p : C → X} {U : Set C} (ho : IsOpen U)
    (hp : ContMDiffOn 𝓘(ℝ,C) 𝓘(ℝ,B × V) ∞ p U)
    {s : S} (he : ∀ y, P.f (p y) = s) (t : C) (ht : t ∈ U) : extDeriv (plot Ω p) t = 0 := by
  obtain ⟨q,hx⟩ := RelativeChart.cover P (p t)
  let r := q.c ∘ p
  have hr : ContDiffAt ℝ ∞ r t := contMDiffAt_iff_contDiffAt.mp
    ((q.forward.contMDiffAt (q.c.open_source.mem_nhds hx)).comp t
      (hp.contMDiffAt (ho.mem_nhds ht)))
  have hd := (hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp)

  have vert (a : C) : (fderiv ℝ r t a).1 = 0 := by
    have h : D C B (P.f ∘ p) t a = 0 := by
      rw [show P.f ∘ p = fun _ => s from funext he,D,mfderiv_const]
      rfl
    have hc := mfderiv_comp t (P.smooth.mdifferentiable (by decide) _) hd
    unfold r
    rw [fderiv_comp_plot (q.fd _ hx) hd,q.fst _ hx]
    rw [show D E B P.f (p t) (D C E p t a) = 0 from
      (DFunLike.congr_fun hc a).symm.trans h,map_zero]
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

  ext a
  let z := fun k : Fin 3 => (fderiv ℝ r t (a k)).2
  have hvec : fderiv ℝ r t ∘ a = ![(0,z 0),(0,z 1),(0,z 2)] := by
    funext j
    fin_cases j <;> exact Prod.ext (vert _) rfl
  change extDeriv (plot Ω q.c.symm) (r t) (fderiv ℝ r t ∘ a) = 0
  rw [hvec]
  exact vertical_chart ind smooth q (p t) hx _ _ _

/-- Pulling an inducing two-form back along a map into a single fiber
gives a closed form, even for a nonclosed extension on the total space. -/
theorem closedTwo_of_fiber {M : Type*} [TopologicalSpace M] [ChartedSpace C M]
    {f : M → X} {s : S} (hf : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,B × V) ∞ f)
    (he : ∀ y, P.f (f y) = s) : Subfibrations.ClosedTwo (Subfibrations.pullTwo C f Ω) := by
  intro n p U ho hp x hx
  have h : Subfibrations.onPlot (Subfibrations.pullTwo C f Ω) p =ᶠ[𝓝 x]
      Subfibrations.onPlot Ω (f ∘ p) :=
    Filter.mem_of_superset (ho.mem_nhds hx) fun _ hy => Subfibrations.onPlot_pullTwo hf Ω ho hp hy
  rw [h.extDeriv_eq]
  exact vertical_plot ind smooth ho (hf.comp_contMDiffOn hp) (fun t => he (p t)) x hx

end NonlinearBKNMorphism.Graphs.Hamiltonian
