import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric
import NonlinearBKNMorphism.Geometry.KahlerFibrations.RelativeSymplecticConnection
import NonlinearBKNMorphism.Analysis.Bochner.OrthogonalDbar

/-!
# Smooth symplectic connections of relatively positive forms

Use the vertical duality pairing to correct any pointwise right inverse.
In a product chart the resulting lift is the horizontal lift of the
relative symplectic form. The smoothness theorem for that lift applies
locally without choosing smooth right inverses beforehand.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SymplecticLift

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

open private reverse from NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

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
  {Ω : Subfibrations.TwoForm (B × V) X}

open Sections NonlinearHodge.PaperGeometry.RelativeSymplectic
open private contract from NonlinearBKNMorphism.Geometry.Correspondence.AssociatedMetric

set_option maxHeartbeats 1000000

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "TX" => TangentBundle IX X
local notation "TT" => TangentBundle IX (B × V)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

def Positive (P : ComplexFiberBundleOver B V X S Y) (Ω : Subfibrations.TwoForm (B × V) X) :=
  ∀ x (v : verticalSpace B V P.f x), v ≠ 0 → 0 < val Ω x ![v.val,(P.J x v).val]

def Orthogonal (H : Horizontal P) (Ω : Subfibrations.TwoForm (B × V) X) :=
  ∀ x b (v : verticalSpace B V P.f x), val Ω x ![H.lift x b,v.val] = 0

variable (hp : Positive P Ω)

include hp in
theorem exists_horizontal : ∃ H : Horizontal P, Orthogonal H Ω := by
  obtain ⟨H⟩ := horizontal_nonempty P
  have aux (x : X) : ∃ L : B →ₗ[ℝ] RealT B V x,
      (∀ b, bundleD (B := B) (V := V) P.f x (L b) = b) ∧
      ∀ b (v : verticalSpace B V P.f x), val Ω x ![L b,v.val] = 0 := by
    let A := verticalSpace B V P.f x
    let i := A.subtype
    let M : RealT B V x →ₗ[ℝ] Module.Dual ℝ A :=
      (bilinear (val Ω x)).compl₁₂ LinearMap.id i
    have inj : Function.Injective (M.comp i) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hn
      exact (hp x v hn).ne' (LinearMap.congr_fun hv (P.J x v))
    have sur : Function.Surjective (M.comp i) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank ℝ A = Module.finrank ℝ (Module.Dual ℝ A) by simp)).mp inj
    obtain ⟨R,hR⟩ := (M.comp i).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr sur)
    let C := R.comp (M.comp (H.lift x))
    refine ⟨H.lift x - i.comp C,?_,?_⟩
    · intro b
      rw [LinearMap.sub_apply,map_sub,H.base,LinearMap.comp_apply,
        show bundleD (B := B) (V := V) P.f x (i (C b)) = 0 from (C b).property,sub_zero]
    · intro b v
      have eq : M (i (C b)) = M (H.lift x b) := LinearMap.congr_fun hR (M (H.lift x b))
      change M (H.lift x b - i (C b)) v = 0
      rw [map_sub,eq,sub_self]
      rfl
  choose L h₁ h₂ using aux
  exact ⟨⟨L,h₁⟩,h₂⟩

variable (q : RelativeChart P)

theorem vertical_repr (y : E) (hy : y ∈ q.c.target)
    (v : verticalSpace B V P.f (q.c.symm y)) :
    ∃ w : V, D E E q.c.symm y (0,w) = v.val := by
  have hx := q.c.map_target hy
  refine ⟨(D E E q.c (q.c.symm y) v.val).2,?_⟩
  have he : ((0 : B),(D E E q.c (q.c.symm y) v.val).2) =
      D E E q.c (q.c.symm y) v.val := by
    refine Prod.ext ?_ rfl
    erw [q.fst _ hx,show D E B P.f (q.c.symm y) v.val = 0 from v.property,map_zero]
  have hr := reverse hx (q.fd _ hx) (q.idiff _ (q.c.map_source hx)) v.val
  rw [q.c.right_inv hy] at hr
  rw [he]
  exact hr

include hp in
theorem nondegenerate (y : E) (hy : y ∈ q.c.target) :
    FiberNondegenerate (contract (plot Ω q.c.symm y)) := by
  intro v hv
  let r : verticalSpace B V P.f (q.c.symm y) :=
    ⟨D E E q.c.symm y (0,v),q.vertical y hy v⟩
  have he : r = 0 := by
    by_contra hn
    obtain ⟨w,hw⟩ := vertical_repr q y hy (P.J _ r)
    apply (hp _ r hn).ne'
    have hw' : plot Ω q.c.symm y ![(0,v),(0,w)] = 0 := hv w
    rw [plot_eval,hw] at hw'
    exact hw'
  have eq : D E E q.c.symm y (0,v) = 0 := congrArg Subtype.val he
  have hd := q.direct _ hy (0,v)
  rw [eq,map_zero] at hd
  exact congrArg Prod.snd hd.symm

variable {H : Horizontal P} (orth : Orthogonal H Ω)

include hp in
/-- One smooth family of horizontal lifts over the chart target.
The extension outside the chart is immaterial. -/
theorem local_lift (hs : Subfibrations.SmoothTwo Ω) {x : X} (hx : x ∈ q.c.source) :
    ∃ L : E → B →L[ℝ] E,
      ContDiffAt ℝ ∞ L (q.c x) ∧
      ∀ y ∈ q.c.target, ∀ z : E,
        z = L y z.1 ↔ ∀ v : V, plot Ω q.c.symm y ![z,(0,v)] = 0 := by
  classical
  let coeForm : Coupling.TwoForm E →L[ℝ] Form E := contract
  let α (y : E) := coeForm (plot Ω q.c.symm y)
  let β (y : E) := if y ∈ q.c.target then α y else α (q.c x)
  have he (y : E) (hy : y ∈ q.c.target) : β y = α y := ite_eq_left hy
  have hn (y : E) : FiberNondegenerate (β y) := by
    by_cases hy : y ∈ q.c.target
    · rw [he _ hy]
      exact nondegenerate hp q y hy
    · rw [show β y = α (q.c x) from ite_eq_right hy]
      exact nondegenerate hp q _ (q.c.map_source hx)
  have hu := q.c.open_target.mem_nhds (q.c.map_source hx)
  have hω := (regularity_plot hs q.c.open_target q.inverse).1.contDiffAt hu
  have hβ : ContDiffAt ℝ ∞ β (q.c x) := by
    have hα : ContDiffAt ℝ ∞ α (q.c x) :=
      (show ContDiff ℝ ∞ coeForm from ContinuousLinearMap.contDiff _).contDiffAt.comp _ hω
    exact hα.congr_of_eventuallyEq (Filter.eventually_of_mem hu he)
  refine ⟨_,horizontalLift_contDiffAt β hn hβ,?_⟩
  intro y hy z
  refine (eq_horizontalLift_iff (β y) (hn y) z).trans ?_
  rw [he _ hy]
  rfl

include hp orth in
theorem coordinates (hs : Subfibrations.SmoothTwo Ω) {x : X} (hx : x ∈ q.c.source) :
    ∃ L : E → B →L[ℝ] E, ContDiffAt ℝ ∞ L (q.c x) ∧
      ∀ y ∈ q.c.source, ∀ v : E,
        D E E q.c y (H.lift y (D E B P.f y v)) =
          L (q.c y) (D E E q.c y v).1 := by
  obtain ⟨L,hL,h⟩ := local_lift hp q hs hx
  refine ⟨L,hL,?_⟩
  intro y hy v
  let b := D E B P.f y v
  have hb : (D E E q.c y (H.lift y b)).1 = (D E E q.c y v).1 := by
    erw [q.fst _ hy, q.fst _ hy,show D E B P.f y (H.lift y b) = b from H.base _ _]
  rw [← hb]
  apply (h _ (q.c.map_source hy) _).mpr
  intro w
  have hw := q.vertical _ (q.c.map_source hy) w
  rw [q.c.left_inv hy] at hw
  have hr := reverse hy (q.fd _ hy) (q.idiff _ (q.c.map_source hy)) (H.lift y b)
  erw [plot_eval,hr,q.c.left_inv hy]
  exact orth y b ⟨_,hw⟩

private def project (L : E → B →L[ℝ] E) (t : TT) : TT :=
  ⟨t.1, (show E from t.2) - L t.1 t.2.1⟩

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] in
private theorem project_smooth {L : E → B →L[ℝ] E} {y : E}
    (h : ContDiffAt ℝ ∞ L y) (v : E) :
    ContMDiffAt (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (project L) (⟨y,v⟩ : TT) := by
  let t : TT := ⟨y,v⟩
  have hv : ContMDiffAt (ModelWithCorners.prod IX IX) IX ∞
      (fun q : TT => (show E from q.2)) t := by
    simpa only [trivializationAt_model_space_apply] using!
      (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := ModelWithCorners.prod IX IX)
        (x := t) (n := ∞))).2
  have hl : ContDiffAt ℝ ∞ (fun p : E × E => p.2 - L p.1 p.2.1) (y,v) :=
    contDiffAt_snd.sub ((h.comp (y,v) contDiffAt_fst).clm_apply
      (contDiffAt_fst.comp (y,v) contDiffAt_snd))
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [trivializationAt_model_space_apply]
  have hm : ContMDiffAt 𝓘(ℝ,E × E) IX ∞ (fun p : E × E => p.2 - L p.1 p.2.1) (y,v) :=
    contMDiffAt_iff_contDiffAt.mpr hl
  have he := hm.comp t ((Bundle.contMDiffAt_proj _).prodMk_space hv)
  exact he

include hp orth in
theorem smooth_projector (hs : Subfibrations.SmoothTwo Ω) :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun t : TX => (⟨t.1,t.2 - H.lift t.1 (bundleD (B := B) (V := V) P.f t.1 t.2)⟩ : TX)) := by
  intro t
  obtain ⟨i,hi⟩ := RelativeChart.cover P t.1
  obtain ⟨L,hL,he⟩ := coordinates hp i orth hs hi
  have hf := i.forward.contMDiffAt (i.c.open_source.mem_nhds hi)
  have hg := i.inverse.contMDiffAt (i.c.open_target.mem_nhds (i.c.map_source hi))
  have h₁ := hf.contMDiffAt_tangentMap (X := t) (m := ∞) (by simp)
  have h₂ := (project_smooth hL (D E E i.c t.1 t.2)).comp t h₁
  apply ((hg.contMDiffAt_tangentMap (X := project L ⟨i.c t.1,D E E i.c t.1 t.2⟩)
    (m := ∞) (by simp)).comp t h₂).congr_of_eventuallyEq
  have hπ : ContinuousAt (fun u : TX => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  filter_upwards [hπ.eventually (i.c.open_source.eventually_mem hi)] with u hu
  let w : E := (show E from u.2) - (show E from H.lift u.1 (D E B P.f u.1 u.2))
  have hv := reverse hu (i.fd _ hu) (i.idiff _ (i.c.map_source hu)) w
  have eq : D E E i.c u.1 w =
      D E E i.c u.1 u.2 - L (i.c u.1) (D E E i.c u.1 u.2).1 := by
    unfold w
    erw [map_sub,he _ hu]
  exact congrArg₂ (fun (x : X) (v : E) => (⟨x,v⟩ : TX)) (i.c.left_inv hu).symm
    (hv.symm.trans (congrArg (D E E i.c.symm (i.c u.1)) eq))

include hp in
theorem exists_connection (hs : Subfibrations.SmoothTwo Ω) :
    ∃ K : RealConnection B V P.f, ∀ x b (v : verticalSpace B V P.f x),
      val Ω x ![K.lift x b,v.val] = 0 := by
  obtain ⟨J,hJ⟩ := exists_horizontal hp
  exact ⟨⟨P.smooth,J.lift,J.base,smooth_projector hp hJ hs⟩,hJ⟩

end NonlinearBKNMorphism.Bochner.SymplecticLift
