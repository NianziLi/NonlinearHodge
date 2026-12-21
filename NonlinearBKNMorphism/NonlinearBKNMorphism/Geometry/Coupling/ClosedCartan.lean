import NonlinearBKNMorphism.Geometry.Coupling.GlobalPlots
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection
import NonlinearBKNMorphism.Geometry.Correspondence.MixedGraph
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Cartan's formula and commutators on a smooth manifold

Only the germs of the vector fields at the evaluation point are used.
The chart chosen at that point identifies the manifold bracket with
the ordinary bracket of the pulled-back fields.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Set Filter VectorField
open scoped Manifold Topology ContDiff

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem closed_cyclic {W : A → TwoForm A} {U V Z : A → A} {x : A}
    (hw : DifferentiableAt ℝ W x) (hc : extDeriv W x ![U x,V x,Z x] = 0)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (hz : DifferentiableAt ℝ Z x) :
    fderiv ℝ (pairing W V Z) x (U x) + fderiv ℝ (pairing W Z U) x (V x) +
      fderiv ℝ (pairing W U V) x (Z x) - W x ![lieBracket ℝ U V x, Z x] -
      W x ![lieBracket ℝ V Z x, U x] - W x ![lieBracket ℝ Z U x, V x] = 0 := by
  have h := cartan_two hw hu hv hz
  have hp : pairing W U Z = -pairing W Z U := funext fun y => swap_two _ _ _
  have hb : W x ![lieBracket ℝ U Z x, V x] = -W x ![lieBracket ℝ Z U x, V x] := by
    rw [lieBracket_swap]
    change Graphs.Hamiltonian.bilinear (W x) (-lieBracket ℝ Z U x) (V x) =
      -Graphs.Hamiltonian.bilinear (W x) (lieBracket ℝ Z U x) (V x)
    rw [map_neg, LinearMap.neg_apply]
  rw [hc, hp, fderiv_neg, neg_apply, hb] at h
  have h₀ : (0 : ℝ) = _ := h
  rw [h₀]
  abel

variable [TopologicalSpace X] [ChartedSpace A X]

private def coord (x : X) (U : (y : X) → TangentSpace 𝓘(ℝ,A) y) : A → A :=
  mpullback 𝓘(ℝ,A) 𝓘(ℝ,A) (chartAt A x).symm U

variable [IsManifold 𝓘(ℝ,A) ∞ X] {x : X} {U V Z : (y : X) → TangentSpace 𝓘(ℝ,A) y}

private theorem coord_back (U : (y : X) → TangentSpace 𝓘(ℝ,A) y) {z : A} (hz : z ∈ (chartAt A x).target) :
    D A A (chartAt A x).symm z (coord x U z) = U ((chartAt A x).symm z) := by
  have ht : z ∈ (extChartAt 𝓘(ℝ,A) x).target := by
    rw [extChartAt_target]
    exact ⟨hz, z, rfl⟩
  have hi := isInvertible_mfderivWithin_extChartAt_symm ht
  rw [show range 𝓘(ℝ,A) = univ from range_id, mfderivWithin_univ] at hi
  exact (hi.inverse_apply_eq.mp (show (D A A (chartAt A x).symm z).inverse
    (U ((chartAt A x).symm z)) = coord x U z from rfl)).symm

private theorem coord_center (U : (y : X) → TangentSpace 𝓘(ℝ,A) y) (x : X) : coord x U (chartAt A x x) = U x := by
  have h := coord_back U ((chartAt A x).map_source (mem_chart_source A x))
  have he : D A A (chartAt A x).symm (chartAt A x x) = ContinuousLinearMap.id ℝ A := by
    have h' := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,A)) (x := x)
    rw [show range 𝓘(ℝ,A) = univ from range_id, mfderivWithin_univ] at h'
    exact h'
  rw [he, ContinuousLinearMap.id_apply] at h
  exact h.trans (congrArg (fun y => (U y : A)) ((chartAt A x).left_inv (mem_chart_source _ _)))

private theorem bracket_coord (x : X) (U V : (y : X) → TangentSpace 𝓘(ℝ,A) y) :
    mlieBracket 𝓘(ℝ,A) U V x = lieBracket ℝ (coord x U) (coord x V) (chartAt A x x) := by
  rw [mlieBracket, mlieBracketWithin_apply, preimage_univ, univ_inter]
  apply (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ,A)) (mem_extChartAt_source x)).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self, show range 𝓘(ℝ,A) = univ from range_id, mpullbackWithin_univ,
    mpullbackWithin_univ]
  change lieBracketWithin ℝ (coord x U) (coord x V) univ (chartAt A x x) =
    lieBracket ℝ (coord x U) (coord x V) (chartAt A x x)
  rw [lieBracketWithin_univ]

private theorem action_chart (g : X → ℝ) (U : (y : X) → TangentSpace 𝓘(ℝ,A) y) {z : A}
    (hz : z ∈ (chartAt A x).target) :
    fderiv ℝ (g ∘ (chartAt A x).symm) z (coord x U z) =
      D A ℝ g ((chartAt A x).symm z) (U ((chartAt A x).symm z)) := by
  let e := chartAt A x
  have hi : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) e.symm z :=
    (mdifferentiable_chart _).symm.mdifferentiableAt hz
  by_cases hd : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) g (e.symm z)
  · have h := mfderiv_comp z hd hi
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h (coord x U z)).trans ?_
    exact congrArg (D A ℝ g (e.symm z)) (coord_back U hz)
  · have hn : ¬ DifferentiableAt ℝ (g ∘ e.symm) z := by
      intro h
      have he : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,A) e (e.symm z) :=
        (mdifferentiable_chart _).mdifferentiableAt (e.map_target hz)
      have hh : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) (g ∘ e.symm) (e (e.symm z)) := by
        rw [e.right_inv hz]
        exact h.mdifferentiableAt
      apply hd
      apply (hh.comp _ he).congr_of_eventuallyEq
      filter_upwards [e.open_source.eventually_mem (e.map_target hz)] with y hy
      exact congrArg g (e.left_inv hy).symm
    change fderiv ℝ (g ∘ e.symm) z _ = mfderiv 𝓘(ℝ,A) 𝓘(ℝ,ℝ) g (e.symm z) _
    rw [fderiv_zero_of_not_differentiableAt hn, mfderiv_zero_of_not_mdifferentiableAt hd]
    rfl

private theorem action_center (g : X → ℝ) (x : X) (U : (y : X) → TangentSpace 𝓘(ℝ,A) y) :
    D A ℝ g x (U x) = fderiv ℝ (g ∘ (chartAt A x).symm) (chartAt A x x)
      (coord x U (chartAt A x x)) := by
  have h := action_chart g U ((chartAt A x).map_source (mem_chart_source A x))
  exact (h.trans (congrArg (fun y => D A ℝ g y (U y))
    ((chartAt A x).left_inv (mem_chart_source A x)))).symm

variable [FiniteDimensional ℝ A]
    (hU : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)

include hU in
private theorem coord_diff : DifferentiableAt ℝ (coord x U) (chartAt A x x) := by
  have h := MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField
    (V := U) (s := univ) (hU.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  rw [preimage_univ, univ_inter, show range 𝓘(ℝ,A) = univ from range_id, mpullbackWithin_univ] at h
  change DifferentiableWithinAt ℝ (coord x U) univ (chartAt A x x) at h
  exact differentiableWithinAt_univ.mp h

omit [FiniteDimensional ℝ A] in
private theorem pair_coord (W : Subfibrations.TwoForm A X) (V Z : (y : X) → TangentSpace 𝓘(ℝ,A) y)
    {z : A} (hz : z ∈ (chartAt A x).target) :
    pairing (plot W (chartAt A x).symm) (coord x V) (coord x Z) z =
      val W ((chartAt A x).symm z) ![V ((chartAt A x).symm z), Z ((chartAt A x).symm z)] := by
  have he : (D A A (chartAt A x).symm z) ∘ ![coord x V z, coord x Z z] =
      ![V ((chartAt A x).symm z), Z ((chartAt A x).symm z)] := by
    funext i
    fin_cases i
    · exact coord_back V hz
    · exact coord_back Z hz
  exact congrArg (val W ((chartAt A x).symm z)) he

omit [FiniteDimensional ℝ A] in
private theorem derivative_pair (W : Subfibrations.TwoForm A X) (x : X)
    (U V Z : (y : X) → TangentSpace 𝓘(ℝ,A) y) :
    D A ℝ (fun y => val W y ![V y,Z y]) x (U x) =
      fderiv ℝ (pairing (plot W (chartAt A x).symm) (coord x V) (coord x Z))
        (chartAt A x x) (coord x U (chartAt A x x)) := by
  have he : (fun y => val W y ![V y,Z y]) ∘ (chartAt A x).symm =ᶠ[𝓝 (chartAt A x x)]
      pairing (plot W (chartAt A x).symm) (coord x V) (coord x Z) := by
    filter_upwards [(chartAt A x).open_target.eventually_mem
      ((chartAt A x).map_source (mem_chart_source A x))] with z hz
    exact (pair_coord W V Z hz).symm
  rw [action_center, he.fderiv_eq]

omit [FiniteDimensional ℝ A] in
private theorem bracket_pair (W : Subfibrations.TwoForm A X) (x : X)
    (U V Z : (y : X) → TangentSpace 𝓘(ℝ,A) y) :
    val W x ![mlieBracket 𝓘(ℝ,A) U V x,Z x] = plot W (chartAt A x).symm (chartAt A x x)
      ![lieBracket ℝ (coord x U) (coord x V) (chartAt A x x),coord x Z (chartAt A x x)] := by
  let P := mlieBracket 𝓘(ℝ,A) U V
  have h := pair_coord W P Z ((chartAt A x).map_source (mem_chart_source A x))
  have hh := h.trans (congrArg (fun y => val W y ![P y,Z y])
    ((chartAt A x).left_inv (mem_chart_source A x)))
  unfold pairing at hh
  rw [(coord_center P x).trans (bracket_coord x U V)] at hh
  exact hh.symm

private theorem cartan_at {W : Subfibrations.TwoForm A X}
    (hs : Subfibrations.SmoothTwo W) (hc :
      extDeriv (plot W (chartAt A x).symm) (chartAt A x x) ![U x,V x,Z x] = 0)
    (hU : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hV : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hZ : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle 𝓘(ℝ,A) X)) x) :
    D A ℝ (fun y => val W y ![V y,Z y]) x (U x) +
    D A ℝ (fun y => val W y ![Z y,U y]) x (V x) +
    D A ℝ (fun y => val W y ![U y,V y]) x (Z x) -
    val W x ![mlieBracket 𝓘(ℝ,A) U V x,Z x] -
    val W x ![mlieBracket 𝓘(ℝ,A) V Z x,U x] -
    val W x ![mlieBracket 𝓘(ℝ,A) Z U x,V x] = 0 := by
  let e := chartAt A x
  have hz := e.map_source (mem_chart_source A x)
  have hw := regularity_plot hs e.open_target contMDiffOn_chart_symm
  rw [derivative_pair, derivative_pair, derivative_pair, bracket_pair, bracket_pair, bracket_pair]
  exact closed_cyclic ((hw.1.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
    (by rw [coord_center U, coord_center V, coord_center Z]; exact hc)
    (coord_diff hU) (coord_diff hV) (coord_diff hZ)

/-- The cyclic Cartan identity for a closed two-form on a real manifold. -/
theorem closed_cartan {W : Subfibrations.TwoForm A X}
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (hU : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hV : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hZ : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle 𝓘(ℝ,A) X)) x) :
    D A ℝ (fun y => val W y ![V y,Z y]) x (U x) +
    D A ℝ (fun y => val W y ![Z y,U y]) x (V x) +
    D A ℝ (fun y => val W y ![U y,V y]) x (Z x) -
    val W x ![mlieBracket 𝓘(ℝ,A) U V x,Z x] -
    val W x ![mlieBracket 𝓘(ℝ,A) V Z x,U x] -
    val W x ![mlieBracket 𝓘(ℝ,A) Z U x,V x] = 0 := by
  apply cartan_at hs _ hU hV hZ
  let e := chartAt A x
  have hz := e.map_source (mem_chart_source A x)
  have hw := regularity_plot hs e.open_target contMDiffOn_chart_symm
  rw [hw.2 hc _ hz]
  rfl

section Mixed

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] {f : X → S}

omit [FiniteDimensional ℝ A] in
private theorem vertical_at_center (v : A) (hv : D A B f x v = 0) :
    D A B (f ∘ (chartAt A x).symm) (chartAt A x x) v = 0 := by
  let e := chartAt A x
  have hx : x ∈ e.source := mem_chart_source A x
  by_cases hd : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) (f ∘ e.symm) (e x)
  · have he : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
      filter_upwards [e.open_source.eventually_mem hx] with y hy
      exact congrArg f (e.left_inv hy)
    have de := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ,B))
    have dc : D A A e x = ContinuousLinearMap.id ℝ A :=
      mfderiv_extChartAt_self (I := 𝓘(ℝ,A)) (x := x)
    rw [mfderiv_comp x hd ((mdifferentiable_chart _).mdifferentiableAt hx)] at de
    have h : D A B (f ∘ e.symm) (e x) (D A A e x v) = 0 :=
      (DFunLike.congr_fun de v).trans hv
    rw [dc, ContinuousLinearMap.id_apply] at h
    exact h
  · exact DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hd) v

/-- The cyclic Cartan identity under mixed closedness. Only the last two
fields need to be vertical, and only at the point of evaluation. -/
theorem mixed_closed_cartan {W : Subfibrations.TwoForm A X}
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed A B f W)
    (hU : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hV : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hZ : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,Z y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hv : D A B f x (V x) = 0) (hz : D A B f x (Z x) = 0) :
    D A ℝ (fun y => val W y ![V y,Z y]) x (U x) +
    D A ℝ (fun y => val W y ![Z y,U y]) x (V x) +
    D A ℝ (fun y => val W y ![U y,V y]) x (Z x) -
    val W x ![mlieBracket 𝓘(ℝ,A) U V x,Z x] -
    val W x ![mlieBracket 𝓘(ℝ,A) V Z x,U x] -
    val W x ![mlieBracket 𝓘(ℝ,A) Z U x,V x] = 0 := by
  let e := chartAt A x
  exact cartan_at hs
    (hc e.symm e.target e.open_target contMDiffOn_chart_symm (e x)
      (e.map_source (mem_chart_source A x)) (U x) (V x) (Z x)
      (vertical_at_center _ hv) (vertical_at_center _ hz)) hU hV hZ

end Mixed

omit [FiniteDimensional ℝ A] in
private theorem second_action (g : X → ℝ) (x : X) (U V : (y : X) → TangentSpace 𝓘(ℝ,A) y) :
    D A ℝ (fun y => D A ℝ g y (V y)) x (U x) =
    fderiv ℝ (fun z => fderiv ℝ (g ∘ (chartAt A x).symm) z (coord x V z))
      (chartAt A x x) (coord x U (chartAt A x x)) := by
  have he : (fun y => D A ℝ g y (V y)) ∘ (chartAt A x).symm =ᶠ[𝓝 (chartAt A x x)]
      (fun z => fderiv ℝ (g ∘ (chartAt A x).symm) z (coord x V z)) := by
    filter_upwards [(chartAt A x).open_target.eventually_mem
      ((chartAt A x).map_source (mem_chart_source A x))] with z hz
    exact (action_chart g V hz).symm
  rw [action_center, he.fderiv_eq]

/-- Acting on a scalar function, the Lie bracket is the commutator. -/
theorem derivative_commutator {g : X → ℝ} (hg : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ g x)
    (hU : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,U y⟩ : TangentBundle 𝓘(ℝ,A) X)) x)
    (hV : ContMDiffAt 𝓘(ℝ,A) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ,A) X)) x) :
    D A ℝ (fun y => D A ℝ g y (V y)) x (U x) -
      D A ℝ (fun y => D A ℝ g y (U y)) x (V x) =
        D A ℝ g x (mlieBracket 𝓘(ℝ,A) U V x) := by
  let e := chartAt A x
  have hx : x ∈ e.source := mem_chart_source A x
  have hi : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hd : ContDiffAt ℝ ∞ (g ∘ e.symm) (e x) :=
    contMDiffAt_iff_contDiffAt.mp (hg.comp_of_eq hi (e.left_inv hx))
  rw [second_action, second_action, action_center g x (mlieBracket 𝓘(ℝ,A) U V),
    (coord_center (mlieBracket 𝓘(ℝ,A) U V) x).trans (bracket_coord x U V)]
  exact (fderiv_apply_lieBracket hd (by simp) (coord_diff hU) (coord_diff hV)).symm

end NonlinearBKNMorphism.Coupling.Global
