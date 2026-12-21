import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Descent and closedness from a parallel comoment

The smoothness and Hamiltonian identity of the curvature potential
follow from the corresponding properties of the comoment on local
sections. Its three horizontal derivatives cancel by parallelism and
the Bianchi identity on the whole fiber. Cartan's formula gives the
remaining cancellation for the horizontal block of the closed form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Sections Subfibrations VectorField
open scoped Manifold ContDiff Topology

universe u v w z

private theorem two_smooth {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace X] [ChartedSpace A X] {x : X} {M : X → Coupling.TwoForm B}
    (h : ∀ a b, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (fun y => M y ![a,b]) x) :
    ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,Coupling.TwoForm B) ∞ M x := by
  let e := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  let T : Coupling.TwoForm B →ₗ[ℝ] (I × I → ℝ) := {
    toFun := fun Ω i => Ω ![e i.1,e i.2]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hin : Function.Injective T := by
    intro Ω Δ he
    have eq : Graphs.Hamiltonian.bilinear Ω = Graphs.Hamiltonian.bilinear Δ := by
      apply e.ext
      intro i
      apply e.ext
      intro j
      exact congrFun he (i,j)
    exact two_ext fun a b => DFunLike.congr_fun (DFunLike.congr_fun eq a) b
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hin)
  have ht : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,I × I → ℝ) ∞ (T ∘ M) x := by
    apply contMDiffAt_pi_module_iff.mpr
    exact fun i => h (e i.1) (e i.2)
  have eq : L.toContinuousLinearMap ∘ (T ∘ M) = M := by
    funext y
    exact DFunLike.congr_fun hL (M y)
  exact eq ▸ (L.toContinuousLinearMap.contDiff.contMDiff _).comp x ht

open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)
  [IsManifold 𝓘(ℝ,E) ∞ N]

variable {P} {K : RealConnection E F P.f} {W : Subfibrations.TwoForm (E × F) Z}
  {U : Z → Coupling.TwoForm E} [FiniteDimensional ℝ E]

variable {c : FiberComoment E F P.f}

variable (rep : c.Represents K U) (law : c.HamiltonianLaw W) (par : c.Parallel K)

include rep law in
theorem FiberComoment.smooth_along : SmoothAlong (V := F) P.f U := by
  intro r x hx
  apply two_smooth
  intro a b
  have h := (law _ _ (curvature_admissible rep r a b) x hx).1
  exact h.congr_of_eventuallyEq (coefficients_eq rep r a b hx)

include rep law par in
theorem FiberComoment.parallel_derivative {s : N} (d : Coordinates E F P.f s)
    {t : E × F} (ht : t ∈ d.c.O ×ˢ d.c.Df) (a b e : E) :
    fderiv ℝ (potential d.c U b e) t (d.fields K a t) =
      c.value (mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K d.center a)
        (curvatureAxis K d.center b e)) (d.c.p t) := by
  let Y := curvatureAxis K d.center b e
  have hy := curvature_admissible rep d.center b e
  have eq : potential d.c U b e =ᶠ[𝓝 t] c.value Y ∘ d.c.p := by
    filter_upwards [(d.c.openO.prod d.c.openDf).mem_nhds ht] with z hz
    rw [Function.comp_apply,← (rep d.center b e _ (d.base_mem hz)).2,coefficients,eval_comp]
    change potential d.c U b e z =
      U (d.c.p z) ![baseAxis d.center b (P.f (d.c.p z)),baseAxis d.center e (P.f (d.c.p z))]
    rw [d.base_axis hz,d.base_axis hz]; rfl
  have h := eq.mfderiv_eq (I := 𝓘(ℝ,E × F)) (I' := 𝓘(ℝ,ℝ))
  have hd := (law _ _ hy _ (d.base_mem ht)).1.mdifferentiableAt (by simp)
  rw [mfderiv_eq_fderiv,mfderiv_comp _ hd ((d.p_smooth ht).mdifferentiableAt (by simp))] at h
  have he : D (E × F) (E × F) d.c.p t (d.fields K a t) =
      horizontalAxis K d.center a (d.c.p t) := by
    rw [d.fields_lift ht K a,horizontalAxis,d.base_axis ht]
  refine (DFunLike.congr_fun h (d.fields K a t)).trans ?_
  change D (E × F) ℝ (c.value Y) (d.c.p t)
    (D (E × F) (E × F) d.c.p t (d.fields K a t)) = _
  rw [he]
  exact (par _ a _ hy _ (d.base_mem ht)).2

variable (hs : SmoothTwo W) (hc : ClosedTwo W)
    (orth : ∀ x a v, D (E × F) E P.f x v = 0 → val W x ![K.lift x a,v] = 0)

include rep law par hs hc orth in
private theorem closed_in_box {s : N} (d : Coordinates E F P.f s)
    {ζ : Subfibrations.TwoForm E N} (hζ : SmoothTwo ζ)
    (he : ∀ x a b, val W x ![K.lift x a,K.lift x b] + U x ![a,b] = val ζ (P.f x) ![a,b]) :
    extDeriv (plot ζ d.c.j) (d.c.k s) = 0 := by
  let h := d.hamiltonian (FiberComoment.smooth_along rep law)
    (FiberComoment.curvature_hamiltonian rep law)
  let q := d.c
  obtain ⟨z,hz⟩ := q.connected.nonempty
  let t := (q.k s,z)
  have ht : t ∈ q.O ×ˢ q.Df := ⟨q.sectionMap q.mem,hz⟩
  have hn := (q.openO.prod q.openDf).mem_nhds ht
  have hd := ((regularity_plot hζ q.openO q.parametrization).1.contDiffAt
    (q.openO.mem_nhds (q.sectionMap q.mem))).differentiableAt (by simp)
  let π := ContinuousLinearMap.fst ℝ E F
  have R := h.pair P.smooth hs hc orth
  have diff_sum (a b e : E) :
      fderiv ℝ (fun x => plot ζ q.j x ![b,e]) (q.k s) a =
        fderiv ℝ (pairing (plot W q.p) (h.H b) (h.H e)) t (h.H a t) +
        c.value (mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K d.center a)
          (curvatureAxis K d.center b e)) (q.p t) := by
    have eq : ((fun x => plot ζ q.j x ![b,e]) ∘ π) =ᶠ[𝓝 t]
        pairing (plot W q.p) (h.H b) (h.H e) + potential q U b e := by
      filter_upwards [hn] with y hy
      have p : P.f (q.p y) = q.j y.1 := q.projection hy
      change plot ζ q.j y.1 ![b,e] =
        plot W q.p y ![h.H b y,h.H e y] + U (q.p y) ![D E E q.j y.1 b,D E E q.j y.1 e]
      rw [plot_eval, plot_eval, h.lift b y hy, h.lift e y hy, ← p]
      exact (he (q.p y) (D E E q.j y.1 b) (D E E q.j y.1 e)).symm
    have diff : DifferentiableAt ℝ (fun x => plot ζ q.j x ![b,e]) (π t) :=
      pairing_differentiable hd (differentiableAt_const b) (differentiableAt_const e)
    have g := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp t diff π.differentiableAt, π.fderiv,
      fderiv_add ((R b e).diff ht) ((h.regular b e).differentiableAt hn)] at g
    have v := DFunLike.congr_fun g (h.H a t)
    have proj : π (h.H a t) = a := h.proj a t ht
    rw [ContinuousLinearMap.comp_apply, proj, add_apply] at v
    exact v.trans (congrArg (fun u : ℝ => _ + u)
      (FiberComoment.parallel_derivative rep law par d ht a b e))
  apply ContinuousAlternatingMap.ext
  intro r
  let a := r 0
  let b := r 1
  let e := r 2
  have er : r = ![a,b,e] := by funext i; fin_cases i <;> rfl
  change extDeriv (plot ζ q.j) (q.k s) r = 0
  rw [er, extDeriv_constant_triple _ hd, diff_sum, diff_sum, diff_sum]
  have jac := FiberComoment.bianchi rep par d.center a b e (q.p t) (d.base_mem ht)
  dsimp only at jac
  have h1 : plot W q.p t ![lieBracket ℝ (h.H a) (h.H b) t,h.H e t] = 0 := by
    rw [swap_two, (R b e).orthK t ht _ ((R a b).curvature_vertical ht), neg_zero]
  have h2 : plot W q.p t ![lieBracket ℝ (h.H a) (h.H e) t,h.H b t] = 0 := by
    rw [swap_two, (R a b).orthK t ht _ ((R a e).curvature_vertical ht), neg_zero]
  have h3 : plot W q.p t ![lieBracket ℝ (h.H b) (h.H e) t,h.H a t] = 0 := by
    rw [swap_two, (R a b).orthH t ht _ ((R b e).curvature_vertical ht), neg_zero]
  have cart := cartan_two ((R a b).smoothW.differentiableAt hn)
    ((h.diff a).differentiableAt hn) ((h.diff b).differentiableAt hn)
    ((h.diff e).differentiableAt hn)
  rw [(R a b).closed t ht, h1, h2, h3, sub_zero, add_zero, sub_zero] at cart
  change (0 : ℝ) = _ at cart
  linarith only [jac, cart]

variable [ConnectedSpace Y]

include rep law hs hc orth in
/-- Descent uses only the smooth Hamiltonian law on local families. -/
theorem bundle_minimal_of_comoment :
    ∃! ζ : Subfibrations.TwoForm E N, SmoothTwo ζ ∧ ∀ x a b,
      val W x ![K.lift x a,K.lift x b] + U x ![a,b] = val ζ (P.f x) ![a,b] :=
  bundle_minimal hs hc orth (FiberComoment.smooth_along rep law)
    (FiberComoment.curvature_hamiltonian rep law)

include rep law par hs hc orth in
/-- Closedness in Corollary 4.6 follows from a parallel fiberwise
comoment and closedness of the original form on the total space. -/
theorem bundle_minimal_closed :
    ∃! ζ : Subfibrations.TwoForm E N, SmoothTwo ζ ∧ ClosedTwo ζ ∧ ∀ x a b,
      val W x ![K.lift x a,K.lift x b] + U x ![a,b] = val ζ (P.f x) ![a,b] := by
  obtain ⟨ζ,⟨hζ,he⟩,uniq⟩ := bundle_minimal_of_comoment rep law hs hc orth
  refine ⟨ζ,⟨hζ,?_,he⟩,fun η hη => uniq η ⟨hη.1,hη.2.2⟩⟩
  apply closed_of_local (A := E × F) (V := F) (f := P.f) hζ
  intro s
  obtain ⟨x,hx⟩ := P.surjective s
  obtain ⟨d,_⟩ := bundle_coordinates P s ⟨x,hx⟩
  exact ⟨d.c,closed_in_box rep law par hs hc orth d hζ he⟩

end NonlinearBKNMorphism.Coupling.Global
