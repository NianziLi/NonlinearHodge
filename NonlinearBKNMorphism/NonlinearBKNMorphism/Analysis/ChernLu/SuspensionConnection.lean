import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionForm
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# The canonical connection from local products

For a suspension with smooth projection, the holomorphic germs of
the presentation determine a unique splitting. Its vertical projector
is smooth by applying a local retraction to the derivative of the
base and fiber coordinates together.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.ProductLift

open Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open Graphs.ComplexCoordinates
open scoped Manifold Topology ContDiff

universe u v w

section Immersion

variable {D A X Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ D] [FiniteDimensional ℝ A]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace Z] [ChartedSpace A Z] [IsManifold 𝓘(ℝ,A) ∞ Z]

/-- Smoothness of an endomorphism of the tangent bundle over the identity
can be tested after applying the tangent map of the immersion. -/
private theorem smooth_of_related {f : X → Z} (t : TangentBundle 𝓘(ℝ,D) X)
    (hf : ∀ᶠ x in 𝓝 t.1, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ f x)
    (hi : Function.Injective (realD D A f t.1))
    {a : X → D → D} {b : Z → A → A}
    (hb : ContMDiff (𝓘(ℝ,A).prod 𝓘(ℝ,A)) (𝓘(ℝ,A).prod 𝓘(ℝ,A)) ∞
      (fun t : TangentBundle 𝓘(ℝ,A) Z => (⟨t.1,b t.1 t.2⟩ : TangentBundle 𝓘(ℝ,A) Z)))
    (h : ∀ᶠ x in 𝓝 t.1, ∀ v, realD D A f x (a x v) = b (f x) (realD D A f x v)) :
    ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) ∞
      (fun t : TangentBundle 𝓘(ℝ,D) X => (⟨t.1,a t.1 t.2⟩ : TangentBundle 𝓘(ℝ,D) X)) t := by
  obtain ⟨g,hg,he⟩ := Graphs.Immersed.leftInverse hf.self_of_nhds hi
  have hg' : ∀ᶠ z in 𝓝 (f t.1), MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,D) g z := by
    have h₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hg.of_le (by simp))
    exact h₁.mono fun _ hz => hz.mdifferentiableAt one_ne_zero
  have hπ : ContinuousAt (fun u : TangentBundle 𝓘(ℝ,D) X => u.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  have h₁ := (hb _).comp t (hf.self_of_nhds.contMDiffAt_tangentMap (X := t) (m := ∞) (by simp))
  apply ((hg.contMDiffAt_tangentMap (X := ⟨f t.1,b (f t.1) (realD D A f t.1 t.2)⟩)
    (m := ∞) (by simp)).comp t h₁).congr_of_eventuallyEq
  filter_upwards [hπ.eventually he.eventuallyEq_nhds, hπ.eventually
    (hf.self_of_nhds.continuousAt.eventually hg'), hπ.eventually hf, hπ.eventually h]
    with u hu hu' huf huh
  have hl := realD_congr (D := D) (A := D) hu
  rw [realD_comp u.1 hu' (huf.mdifferentiableAt (by simp)), realD_id] at hl
  change (⟨u.1,a u.1 u.2⟩ : TangentBundle 𝓘(ℝ,D) X) =
    ⟨g (f u.1),realD A D g (f u.1) (b (f u.1) (realD D A f u.1 u.2))⟩
  have h₀ : g (f u.1) = u.1 := hu.eq_of_nhds
  have hl' : realD A D g (f u.1) (realD D A f u.1 (a u.1 u.2)) = a u.1 u.2 :=
    DFunLike.congr_fun hl _
  exact congrArg₂ (fun (x : X) (v : D) => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,D) X)) h₀.symm
    (hl'.symm.trans (congrArg (realD A D g (f u.1)) (huh u.2)))



end Immersion

section Product

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "IX" => 𝓘(ℝ,B × V)
local notation "TT" => TangentBundle IX (B × V)

private theorem clip_smooth :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun p : TT => (⟨p.1,(0,p.2.2)⟩ : TT)) := by
  intro p
  have hv : ContMDiffAt (ModelWithCorners.prod IX IX) IX ∞ (fun q : TT => (show B × V from q.2)) p := by
    simpa only [trivializationAt_model_space_apply] using!
      (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := ModelWithCorners.prod IX IX) (x := p)
        (n := ∞))).2
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [trivializationAt_model_space_apply]
  have hs : ContMDiffAt IX 𝓘(ℝ,V) ∞ Prod.snd (show B × V from p.2) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  exact contMDiffAt_const.prodMk_space (hs.comp p hv)



variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace D X]

private theorem pair_D {a : X → B} {b : X → V} {x : X}
    (ha : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,B) a x)
    (hb : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,V) b x) (v : D) :
    realD D (B × V) (fun z => (a z,b z)) x v =
      (realD D B a x v, realD D V b x v) := by
  let g : X → B × V := fun z => (a z,b z)
  let p := ContinuousLinearMap.fst ℝ B V
  let q := ContinuousLinearMap.snd ℝ B V
  have hp : MDifferentiableAt IX 𝓘(ℝ,B) p (g x) :=
    mdifferentiableAt_iff_differentiableAt.mpr p.differentiableAt
  have hq : MDifferentiableAt IX 𝓘(ℝ,V) q (g x) :=
    mdifferentiableAt_iff_differentiableAt.mpr q.differentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ,D) IX g x := ha.prodMk_space hb
  have h₁ := realD_comp x hp hg
  have h₂ := realD_comp x hq hg
  rw [realD_model,p.hasFDerivAt.fderiv] at h₁
  rw [realD_model,q.hasFDerivAt.fderiv] at h₂
  exact Prod.ext (DFunLike.congr_fun h₁.symm v) (DFunLike.congr_fun h₂.symm v)

private theorem split_smooth [FiniteDimensional ℝ D] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,D) ∞ X] {a : X → B} {b : X → V}
    {l : X → D → D} (t : TangentBundle 𝓘(ℝ,D) X)
    (ha : ∀ᶠ x in 𝓝 t.1, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ a x)
    (hb : ∀ᶠ x in 𝓝 t.1, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ b x)
    (hi : ∀ v, realD D B a t.1 v = 0 → realD D V b t.1 v = 0 → v = 0)
    (hl : ∀ᶠ x in 𝓝 t.1, ∀ v, realD D B a x (l x v) = 0 ∧
      realD D V b x (l x v) = realD D V b x v) :
    ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) ∞
      (fun z : TangentBundle 𝓘(ℝ,D) X => (⟨z.1,l z.1 z.2⟩ : TangentBundle 𝓘(ℝ,D) X)) t := by
  apply smooth_of_related (f := fun z => (a z,b z)) (b := fun _ v => (0,v.2)) t _ _
    (clip_smooth (B := B) (V := V))
  · filter_upwards [ha,hb,hl] with x h₁ h₂ hx
    intro v
    have h := pair_D (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp))
    rw [h, h, (hx v).1, (hx v).2]
  · filter_upwards [ha,hb] with x h₁ h₂ using h₁.prodMk_space h₂
  · intro v w h
    have h₀ := pair_D (ha.self_of_nhds.mdifferentiableAt (by simp))
      (hb.self_of_nhds.mdifferentiableAt (by simp))
    rw [h₀,h₀] at h
    exact sub_eq_zero.mp (hi _ (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst h))
      (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd h)))

end Product

section LocalChart
variable {D E X Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℝ,E) ∞ Z]

private theorem chart_data {g : X → Z} {x : X}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g z) :
    let c := chartAt E (g x)
    Function.Injective (realD E E c (g x)) ∧
    ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (c ∘ g) z ∧
      ∀ v, realD D E (c ∘ g) z v = realD E E c (g z) (realD D E g z v) := by
  intro c
  have hx : g x ∈ c.source := mem_chart_source E _
  have ha {y} (hy : y ∈ c.source) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c (g x)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  refine ⟨(realD_left_inv c hx ((ha hx).mdifferentiableAt (by simp))
    (hb.mdifferentiableAt (by simp))).injective,?_⟩
  filter_upwards [h,h.self_of_nhds.continuousAt.eventually (c.open_source.eventually_mem hx)]
    with z hz hz'
  exact ⟨(ha hz').comp z hz,fun v => DFunLike.congr_fun
    (realD_comp z ((ha hz').mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))) v⟩

end LocalChart

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    (C : A.Charts B V) (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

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


include C hf in
theorem read_injective_vertical (p : P.carrier) (x : X) (hx : f x = A.π p)
    (v : B × V) (hv : D (B × V) B f x v = 0)
    (h₀ : D (B × V) Y.model (A.read p) x v = 0) : v = 0 := by
  have ht : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  have ht' : Tendsto f (𝓝 x) (𝓝 (A.π p)) := hx ▸ hf.continuous.continuousAt.tendsto
  let t := fun w : X => (C.branch p (f w), A.read p w)
  let e := Function.uncurry A.display
  have he : e ∘ t =ᶠ[𝓝 x] id := by
    filter_upwards [(ht.comp ht').eventually (A.inverse p), ht'.eventually (C.right p)]
      with z h₁ hz
    let r := C.branch p (f z)
    let y := A.read r z
    have h : A.display r y = z := A.display_read r z hz.symm
    have hy : A.read p z = y := (congrArg (A.read p) h.symm).trans (h₁ y)
    change A.display r (A.read p z) = z
    rw [hy, h]
  have h₁ := real_of_hol (C.local_inverse p)
  rw [← hx] at h₁
  have h₂ := real_of_hol (read_hol A C p x hx)
  have h₃ := hf.mdifferentiable (by simp) x
  let I₁ := 𝓘(ℝ,B × V)
  let I₂ := 𝓘(ℝ,P.model).prod 𝓘(ℝ,Y.model)
  have h₄ : MDifferentiableAt I₂ I₁ e (t x) :=
    by
      let g : P.model × Y.model → B × V := chartAt (B × V) (e (t x)) ∘ e ∘ (chartAt (ModelProd P.model Y.model) (t x)).symm
      let z : P.model × Y.model := chartAt (ModelProd P.model Y.model) (t x) (t x)
      have hw : DifferentiableWithinAt ℂ g (Set.range (id : P.model × Y.model → P.model × Y.model)) z :=
        (C.product (t x)).differentiableWithinAt_writtenInExtChartAt
      rw [Set.range_id, differentiableWithinAt_univ] at hw
      rw [mdifferentiableAt_iff]
      refine ⟨(C.product (t x)).continuousAt,?_⟩
      change DifferentiableWithinAt ℝ g (Set.range (id : P.model × Y.model → P.model × Y.model)) z
      rw [Set.range_id, differentiableWithinAt_univ]
      exact hw.restrictScalars ℝ
  have h : MDifferentiableAt I₁ I₂ t x := (h₁.comp x h₃).prodMk h₂
  have hz : mfderiv I₁ I₂ t x v = 0 := by
    erw [mfderiv_prodMk (h₁.comp x h₃) h₂, mfderiv_comp x h₁ h₃]
    change (D B P.model (C.branch p) (f x) (D (B × V) B f x v),
      D (B × V) Y.model (A.read p) x v) = (0,0)
    rw [hv,h₀,map_zero]
  have hd := he.mfderiv_eq (I := I₁) (I' := I₁)
  rw [mfderiv_comp _ h₄ h, mfderiv_id] at hd
  have hh : mfderiv I₂ I₁ e (t x) (mfderiv I₁ I₂ t x v) = v := DFunLike.congr_fun hd v
  rw [hz,map_zero] at hh
  exact hh.symm


variable [ContinuousConstSMul Γ P.carrier]

/-- Base velocity and vanishing of the derivative of every sheetwise fiber coordinate. -/
def Lifts (x : X) (b : B) (v : B × V) : Prop :=
  D (B × V) B f x v = b ∧
  ∀ q, f x = A.π q → D (B × V) Y.model (A.read q) x v = 0

include C hf in
theorem leaf_lifts (p : P.carrier) (y : Y.carrier) (v : P.model) :
    Lifts A (B := B) (V := V) (A.display p y) (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)
      (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) (fun q => A.display q y) p v) := by
  let e := fun q => A.display q y
  have he : MDifferentiableAt 𝓘(ℂ,P.model) 𝓘(ℂ,B × V) e p :=
    (C.product (p,y)).comp (f := fun q => (q,y)) p
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [← real_derivative (f := fun q => A.display q y) he, ← real_derivative (C.projection p)]
  constructor
  · have h : f ∘ e = A.π := funext fun q => A.projects q y
    have h₁ := realD_comp p (hf.mdifferentiable (by simp) _) (real_of_hol he)
    rw [h] at h₁
    exact DFunLike.congr_fun h₁.symm v
  · intro q hq
    obtain ⟨γ,rfl⟩ := A.transitive p q ((A.projects p y).symm.trans hq)
    have h : A.read (γ • p) ∘ e =ᶠ[𝓝 p] fun _ => γ • y := by
      filter_upwards [(continuous_const_smul γ).continuousAt.eventually
        (A.inverse (γ • p))] with r hr
      change A.read (γ • p) (A.display r y) = γ • y
      rw [← A.orbit γ r y]
      exact hr _
    have h₁ := h.mfderiv_eq (I := 𝓘(ℝ,P.model)) (I' := 𝓘(ℝ,Y.model))
    rw [mfderiv_comp (f := e) p (real_of_hol (read_hol A C _ _ hq)) (real_of_hol he), mfderiv_const] at h₁
    exact DFunLike.congr_fun h₁ v

omit [ContinuousConstSMul Γ P.carrier] in
include C hf in
private theorem lift_unique (x : X) (b : B) (v w : B × V)
    (hv : Lifts A x b v) (hw : Lifts A x b w) : v = w := by
  obtain ⟨p,hp⟩ := A.onto (f x)
  apply sub_eq_zero.mp
  exact read_injective_vertical A C hf p x hp.symm _
    (by rw [map_sub,hv.1,hw.1,sub_self])
    (by rw [map_sub,hv.2 p hp.symm,hw.2 p hp.symm,sub_self])

include C hf in
theorem exists_lift (x : X) (b : B) : ∃! v : B × V, Lifts A x b v := by
  obtain ⟨p,y,rfl⟩ := A.cover x
  obtain ⟨v,rfl⟩ := A.projection_surjective C p b
  have hl := leaf_lifts A C hf p y v
  refine ⟨_,hl,?_⟩
  exact fun _ hz => lift_unique A C hf _ _ _ _ hz hl

def lift (x : X) : B →ₗ[ℝ] B × V where
  toFun b := (exists_lift A C hf x b).choose
  map_add' b d := by
    have h₁ := (exists_lift A C hf x b).choose_spec.1
    have h₂ := (exists_lift A C hf x d).choose_spec.1
    apply Eq.symm
    apply (exists_lift A C hf x (b + d)).choose_spec.2
    exact ⟨by rw [map_add,h₁.1,h₂.1],fun q hq => by rw [map_add,h₁.2 q hq,h₂.2 q hq,add_zero]⟩
  map_smul' r b := by
    have h := (exists_lift A C hf x b).choose_spec.1
    apply Eq.symm
    apply (exists_lift A C hf x (r • b)).choose_spec.2
    exact ⟨by rw [map_smul,h.1]; rfl,fun q hq => by rw [map_smul,h.2 q hq,smul_zero]⟩

theorem lift_spec (x : X) (b : B) : Lifts A x b (lift A C hf x b) :=
  (exists_lift A C hf x b).choose_spec.1

omit [ContinuousConstSMul Γ P.carrier] in
include C hf in
private theorem read_over_sheet (p : P.carrier) (x : X) (hx : f x = A.π p) :
    ∀ᶠ z in 𝓝 x, ∃ q, f z = A.π q ∧ A.read p =ᶠ[𝓝 z] A.read q := by
  have ht (q : P.carrier) : Tendsto (C.branch q) (𝓝 (A.π q)) (𝓝 q) := by
    simpa only [C.center] using (C.local_inverse q).continuousAt.tendsto
  have hf (z : X) (r : P.carrier) (hz : f z = A.π r) :
      Tendsto f (𝓝 z) (𝓝 (A.π r)) := hz ▸ hf.continuous.continuousAt.tendsto
  filter_upwards [((ht p).comp (hf x p hx)).eventually (A.inverse p).eventually_nhds,
    (hf x p hx).eventually (C.right p)] with z hp hh
  let q := C.branch p (f z)
  have hq : f z = A.π q := hh.symm
  refine ⟨q,hq,?_⟩
  have h := (ht q).comp (hf z q hq)
  filter_upwards [h.eventually hp,h.eventually (A.inverse q),
    (hf z q hq).eventually (C.right q)] with w h₁ h₂ hw
  let r := C.branch q (f w)
  let y := A.read r w
  have he : A.display r y = w := A.display_read r w hw.symm
  rw [← he]
  exact (h₁ y).trans (h₂ y).symm

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

/-- A smooth real Ehresmann splitting, obtained from the holomorphic
local products alone once the projection is smooth. -/
def connection : RealConnection B V f where
  smoothProjection := hf
  lift := lift A C hf
  right x b := (lift_spec A C hf x b).1
  smooth := by
    let _ := Graphs.realBaseSmooth B S
    let _ := Graphs.realBaseSmooth Y.model Y.carrier
    let _ : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
    let _ : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
    let _ : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model
    intro t
    obtain ⟨p,hp⟩ := A.onto (f t.1)
    have he := read_over_sheet A C hf p t.1 hp.symm
    have hr : ∀ᶠ z in 𝓝 t.1, ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,Y.model) ∞ (A.read p) z := by
      filter_upwards [he.eventually_nhds] with z hz
      apply smooth_of_germ
      filter_upwards [hz] with w hw
      obtain ⟨q,hq,hg⟩ := hw
      exact (read_hol A C q _ hq).congr_of_eventuallyEq hg
    obtain ⟨ha,ha'⟩ := chart_data (x := t.1) (Filter.Eventually.of_forall hf)
    obtain ⟨hb,hb'⟩ := chart_data hr
    let l := fun (x : X) (v : B × V) => v - lift A C hf x (realD (B × V) B f x v)
    apply split_smooth (l := l) t (ha'.mono fun _ hz => hz.1) (hb'.mono fun _ hz => hz.1)
    · intro v hv hw
      apply read_injective_vertical A C hf p _ hp.symm v
      · rw [ha'.self_of_nhds.2] at hv
        exact ha (hv.trans (map_zero _).symm)
      · rw [hb'.self_of_nhds.2] at hw
        exact hb (hw.trans (map_zero _).symm)
    · filter_upwards [ha',hb',he] with x h₁ h₂ hx
      obtain ⟨q,hq,hg⟩ := hx
      intro v
      have hw := lift_spec A C hf x (realD (B × V) B f x v)
      have h₃ : realD (B × V) B f x (l x v) = 0 := by
        unfold l
        rw [map_sub]
        exact sub_eq_zero.mpr hw.1.symm
      have h₄ : realD (B × V) Y.model (A.read p) x (l x v) =
          realD (B × V) Y.model (A.read p) x v := by
        unfold l
        rw [realD_congr hg,map_sub]
        exact sub_eq_self.mpr (hw.2 q hq)
      rw [h₁.2,h₂.2,h₂.2,h₃,h₄,map_zero]
      exact ⟨rfl,rfl⟩

theorem parallel : A.Parallel (connection A C hf) := by
  intro p y v
  exact (exists_lift A C hf _ _).choose_spec.2 _ (leaf_lifts A C hf p y v)

theorem unique (H : RealConnection B V f) (h : A.Parallel H) :
    H = connection A C hf := by
  have he : H.lift = (connection A C hf).lift := by
    funext x
    apply LinearMap.ext
    intro b
    obtain ⟨p,y,rfl⟩ := A.cover x
    obtain ⟨v,rfl⟩ := A.projection_surjective C p b
    exact (h p y v).symm.trans (parallel A C hf p y v)
  cases H
  cases h' : connection A C hf
  rw [h'] at he
  cases he
  rfl

end NonlinearBKNMorphism.ChernLu.Normal.ProductLift

