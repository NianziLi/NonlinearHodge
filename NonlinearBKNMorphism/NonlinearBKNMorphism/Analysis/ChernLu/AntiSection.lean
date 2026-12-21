import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionConnection

/-!
# An antiholomorphic equivariant lift in local coordinates

An antiholomorphic map here is a real differentiable map with
conjugate-linear tangent maps. Local inverse branches of the covering
identify its derivatives with the vertical derivatives of the section.
The sign of the pullback is recorded in the original orientation.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open Graphs.ComplexCoordinates
open scoped Manifold Topology ContDiff ComplexConjugate

universe u v w

private theorem real_of_hol {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := by
  let g := chartAt F (f x) ∘ f ∘ (chartAt E x).symm
  let p := chartAt E x x
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : E → E)) p :=
    hf.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt,?_⟩
  change DifferentiableWithinAt ℝ g (Set.range (id : E → E)) p
  rw [Set.range_id, differentiableWithinAt_univ]
  exact hw.restrictScalars ℝ


section Calculus
variable {E F G X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace Z] [ChartedSpace G Z]
    {f : X → Y} {g : Y → Z} {x : X}

def At (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
    (f : X → Y) (x : X) : Prop :=
  MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x ∧
  ∀ (z : ℂ) (v : E), realD E F f x (z • v) = conj z • realD E F f x v

theorem hol_linear (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) (z : ℂ) (v : E) :
    realD E F f x (z • v) = z • realD E F f x v := by
  let L : E →L[ℂ] F := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x
  have he (w : E) : realD E F f x w = L w := real_derivative h w
  rw [he,he,map_smul]

theorem At.comp (hg : At F G g (f x)) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) :
    At E G (g ∘ f) x := by
  refine ⟨hg.1.comp x (real_of_hol hf), fun z v => ?_⟩
  rw [realD_comp x hg.1 (real_of_hol hf),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hol_linear hf,hg.2]

theorem At.postcomp (hf : At E F f x) (hg : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,G) g (f x)) :
    At E G (g ∘ f) x := by
  refine ⟨(real_of_hol hg).comp x hf.1, fun z v => ?_⟩
  rw [realD_comp x (real_of_hol hg) hf.1,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hf.2,hol_linear hg]

theorem At.congr {g : X → Y} (h : At E F f x) (he : g =ᶠ[𝓝 x] f) :
    At E F g x := by
  exact ⟨h.1.congr_of_eventuallyEq he,fun z v => by rw [realD_congr he, h.2]⟩

end Calculus

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    (C : A.Charts B V)
    (u : SmoothSection B V f)

def Lift : Prop :=
  ∀ p, At P.model Y.model (A.lift ⟨u.map,u.right⟩).val p

def sheet (p : P.carrier) := A.read p ∘ u.map

variable (hu : Lift A u)

include C hu in
theorem sheet_anti (p : P.carrier) : At B Y.model (sheet A u p) (A.π p) := by
  apply ((hu (C.branch p (A.π p))).comp (C.local_inverse p)).congr
  have ht : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  filter_upwards [C.right p,ht.eventually (A.inverse p)] with s hs hi
  let q := C.branch p s
  let y := (A.lift ⟨u.map,u.right⟩).val q
  have he : A.display q y = u.map s := (A.lift_apply ⟨u.map,u.right⟩ q).trans (congrArg u.map hs)
  change A.read p (u.map s) = y
  rw [← he]
  exact hi _

include C hu in
theorem sheet_near (p : P.carrier) :
    ∀ᶠ s in 𝓝 (A.π p), At B Y.model (sheet A u p) s := by
  have ht (q : P.carrier) : Tendsto (C.branch q) (𝓝 (A.π q)) (𝓝 q) := by
    simpa only [C.center] using (C.local_inverse q).continuousAt.tendsto
  filter_upwards [(ht p).eventually (A.inverse p).eventually_nhds,C.right p] with s hh hs
  let q := C.branch p s
  have hq : A.π q = s := hs
  rw [← hq]
  apply (sheet_anti A C u hu q).congr
  filter_upwards [(ht q).eventually hh, (ht q).eventually (A.inverse q),C.right q]
    with t h₁ h₂ ht'
  let r := C.branch q t
  let y := A.read r (u.map t)
  have he : A.display r y = u.map t := A.display_read r _ ((u.right t).trans ht'.symm)
  change A.read p (u.map t) = A.read q (u.map t)
  rw [← he,h₁ y,h₂ y]

variable (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    [ContinuousConstSMul Γ P.carrier]
    (hi : Isometric Γ Y η)
    [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (H : RealConnection B V f)

def sectionTwo (s : S) (v w : B) : ℝ :=
  val (Subfibrations.pullTwo B u.map (totalForm A η (B := B) (V := V))) s ![v,w]

include C H hη hi in
theorem pull_near (p : P.carrier) :
    ∀ᶠ s in 𝓝 (A.π p), ∀ v w, sectionTwo A u η s v w =
      val η (sheet A u p s) ![realD B Y.model (sheet A u p) s v,
        realD B Y.model (sheet A u p) s w] := by
  have he := (u.smooth (A.π p)).continuousAt
  filter_upwards [he.eventually (total_local A H C η hη hi p (u.map (A.π p)) (u.right _)),
    he.eventually (read_over_sheet A H C p (u.map (A.π p)) (u.right _))] with s hs hr
  obtain ⟨q,hq,hg⟩ := hr
  have hd := real_of_hol ((read_hol A C q _ hq).congr_of_eventuallyEq hg)
  have hc := realD_comp s (f := u.map) hd (u.smooth.mdifferentiable (by simp) _)
  intro v w
  refine (val_pull u.map (totalForm A η (B := B) (V := V)) s v w).trans ?_
  unfold val
  rw [hs]
  refine (val_pull (A.read p) η (u.map s) _ _).trans ?_
  unfold sheet
  rw [hc]
  rfl

include C H hu hi in
theorem energy_near (p : P.carrier) :
    ∀ᶠ s in 𝓝 (A.π p), ∀ v, -sectionTwo A u η s v (I • v) =
      ‖unitary η hη (sheet A u p s) (realD B Y.model (sheet A u p) s v)‖ ^ 2 := by
  filter_upwards [pull_near A C u η hη hi H p,sheet_near A C u hu p] with s hs ha
  intro v
  rw [hs,ha.2,conj_I,neg_smul,unitary_norm]
  let w := realD B Y.model (sheet A u p) s v
  let T := Graphs.Hamiltonian.bilinear (val η (sheet A u p s))
  change -T w (-(I • w)) = T w (I • w)
  rw [map_neg,neg_neg]

def fiber (p : P.carrier) := sheet A u p (A.π p)

def raw (p : P.carrier) : B → Model Y.model :=
  unitary η hη (fiber A u p) ∘ chartAt Y.model (fiber A u p) ∘ sheet A u p ∘ (chartAt B (A.π p)).symm

omit [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem raw_center (p : P.carrier) :
    raw A u η hη p (chartAt B (A.π p) (A.π p)) =
      position η hη (fiber A u p) (fiber A u p) := by
  unfold raw
  simp only [Function.comp_apply, (chartAt B (A.π p)).left_inv (mem_chart_source B (A.π p))]
  rfl

variable [IsManifold 𝓘(ℂ,B) 1 S]

omit [ContinuousConstSMul Γ P.carrier] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C hu in
theorem raw_near (p : P.carrier) :
    let s := A.π p
    let y := fiber A u p
    ∀ᶠ x in 𝓝 (chartAt B s s),
      let t := (chartAt B s).symm x
      At B (Model Y.model) (raw A u η hη p) x ∧
      ∀ v, fderiv ℝ (raw A u η hη p) x (chartD (B := B) s t v) =
        unitary η hη y (chartD (B := Y.model) y (sheet A u p t)
          (realD B Y.model (sheet A u p) t v)) := by
  intro s y
  let a := chartAt B s
  let b := chartAt Y.model y
  let U := unitary η hη y
  let φ := sheet A u p
  have ht := near_center (B := B) s
  have hy : Tendsto φ (𝓝 s) (𝓝 y) := (sheet_anti A C u hu p).1.continuousAt
  filter_upwards [ht.eventually (sheet_near A C u hu p), in_target (B := B) s,
    (hy.comp ht).eventually (b.open_source.mem_nhds (mem_chart_source _ y))]
    with x hx ht' hy'
  intro t
  have ha := chart_hol s (a.map_target ht')
  have hb := chart_hol y hy'
  have hU : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Model Y.model) U (b (φ t)) :=
    mdifferentiableAt_iff_differentiableAt.mpr U.differentiableAt
  have h : At B (Model Y.model) (raw A u η hη p) x :=
    ((hx.comp (symm_hol s ht')).postcomp hb).postcomp hU
  refine ⟨h,fun v => ?_⟩
  have he : raw A u η hη p ∘ a =ᶠ[𝓝 t] U ∘ b ∘ φ := by
    filter_upwards [a.open_source.eventually_mem (a.map_target ht')] with z hz
    exact congrArg (U ∘ b ∘ φ) (a.left_inv hz)
  have hw : At B (Model Y.model) (raw A u η hη p) (a t) := by
    rw [show a t = x from a.right_inv ht']
    exact h
  have eq := realD_congr (D := B) (A := Model Y.model) he
  rw [realD_comp t hw.1 (real_of_hol ha),
      realD_comp t (real_of_hol hU) ((real_of_hol hb).comp t hx.1),
      realD_comp t (real_of_hol hb) hx.1,realD_model,realD_model,
      show a t = x from a.right_inv ht'] at eq
  have e₁ : realD B B a t v = chartD (B := B) s t v := real_derivative ha v
  have e₂ (w : Y.model) : realD Y.model Y.model b (φ t) w =
      chartD (B := Y.model) y (φ t) w := real_derivative hb w
  have e₃ (w : Y.model) : fderiv ℝ U (b (φ t)) w = U w :=
    DFunLike.congr_fun (U.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).fderiv w
  have e := DFunLike.congr_fun eq v
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,e₁] at e
  exact e.trans ((e₃ _).trans (congrArg U (e₂ _)))

end NonlinearBKNMorphism.ChernLu.Normal.Anti

