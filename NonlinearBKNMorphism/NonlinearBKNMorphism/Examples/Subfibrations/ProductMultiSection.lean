import NonlinearBKNMorphism.Examples.Subfibrations.GlobalMultiSection
import NonlinearBKNMorphism.Examples.Subfibrations.ProductCurveConnection
import NonlinearBKNMorphism.Geometry.Correspondence.Section
import NonlinearBKNMorphism.Geometry.Graphs.UnitaryFrame

/-!
# The combined degree for the product in Example 5.28

The ambient form determines the horizontal planes, and the basic
correction vanishes. The lift pair uses the differential of the base
map, which is allowed to vanish. Unitary models are built separately
at each point of the target from its own Hermitian form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

open MeasureTheory Coupling Sections Graphs Graphs.Hamiltonian Bochner
open NzLean.DifferentialGeometry.Bundle214
open scoped Manifold ContDiff Topology

variable {M S Y : Type*} {E : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    {ΩY : Subfibrations.TwoForm E Y}

attribute [local instance] curveCharts

variable (S) in
theorem product_geometry (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY) :
    Subfibrations.SmoothTwo (productForm S ΩY) ∧ Subfibrations.ClosedTwo (productForm S ΩY) ∧
    Subfibrations.TypeEleven (baseComplex (ℂ × E) (S × Y)) (productForm S ΩY) ∧
    ∀ (x : S × Y) (v : E), v ≠ 0 →
      0 < Global.val (productForm S ΩY) x ![(0,v),(0,Complex.I • v)] := by
  refine ⟨Subfibrations.SmoothTwo.pull smooth_second hY.1,
    Subfibrations.ClosedTwo.pull smooth_second hc,?_,?_⟩
  · intro x v w
    let p : ℂ × E := v
    let q : ℂ × E := w
    change Global.val (productForm S ΩY) x ![Complex.I • p,Complex.I • q] =
      Global.val (productForm S ΩY) x ![p,q]
    rw [productForm_apply,productForm_apply]
    exact hY.2.1 x.2 p.2 q.2
  · intro x v hv
    rw [productForm_apply]
    exact hY.2.2 ⟨x.2,v⟩ hv

variable [IsManifold 𝓘(ℂ,ℂ) 1 S] [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E]

attribute [local instance] curveProductManifold

theorem graph_covariant (π : M → S) (u : M → Y)
    (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) (x : M) (a : ℂ) :
    (verticalProjection (productConnection S Y E) (graph π u x)
      (Global.D ℂ (ℂ × E) (graph π u) x a)).val = (0,D (E := E) u x a) := by
  let p := graph π u x
  let v := Global.D ℂ (ℂ × E) (graph π u) x a
  have hf : Global.D (ℂ × E) ℂ Prod.fst p = ContinuousLinearMap.fst ℝ ℂ E := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hv : v.2 = D (E := E) u x a := by
    unfold v Global.D
    rw [modelWithCornersSelf_prod]
    exact vertical_derivative π u hπ hu x a
  change v - (Global.D (ℂ × E) ℂ Prod.fst p v,0) = (0,D (E := E) u x a)
  rw [hf]
  exact Prod.ext (sub_self _) ((sub_zero _).trans hv)

theorem product_horizontal (ΩY : Subfibrations.TwoForm E Y) (x : S × Y) (a : ℂ) (v : ℂ × E) :
    Global.val (productForm S ΩY) x ![(productConnection S Y E).lift x a,v] = 0 := by
  change Global.val (productForm S ΩY) x ![(a,0),v] = 0
  rw [productForm_apply]
  exact (Global.val ΩY x.2).map_coord_zero 0 rfl

theorem product_correction [Nonempty Y] (ΩY : Subfibrations.TwoForm E Y)
    (ζ : Subfibrations.TwoForm ℂ S) :
    (∀ (x : S × Y) (a b : ℂ),
      Global.val (productForm S ΩY) x
        ![(productConnection S Y E).lift x a,(productConnection S Y E).lift x b] =
      Global.val ζ x.1 ![a,b]) ↔ ζ = 0 := by
  constructor
  · intro h
    funext s
    apply Global.two_ext (A := ℂ)
    intro a b
    let x := (s,Classical.arbitrary Y)
    exact (h x a b).symm.trans (product_horizontal ΩY x a _)
  · rintro rfl x a b
    exact product_horizontal ΩY x a _

variable (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)

include hY in
theorem horizontal_iff (x : S × Y) (v : ℂ × E) :
    (∀ b : E, Global.val (productForm S ΩY) x ![v,(0,b)] = 0) ↔
      v = (productConnection S Y E).lift x v.1 := by
  constructor
  · intro h
    refine Prod.ext rfl ?_
    change v.2 = 0
    by_contra hn
    have hpos : 0 < Global.val ΩY x.2 ![v.2,Complex.I • v.2] := hY.2.2 ⟨x.2,v.2⟩ hn
    exact hpos.ne' ((productForm_apply ΩY x v (0,Complex.I • v.2)).symm.trans (h _))
  · intro h b
    exact (congrArg (fun w : ℂ × E => Global.val (productForm S ΩY) x ![w,(0,b)]) h).trans
      (product_horizontal ΩY x v.1 _)

local instance productFiberReal : IsManifold 𝓘(ℝ,E) ∞ Y := realBaseSmooth E Y
local instance productFiniteReal : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

/-- Hermitian pairing on the fiber in the original tangent model. -/
def targetMetric (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY) (y : Y) :
    Graphs.Hermitian E ((Complex.I • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ) := by
  let W := bilinear (Global.val ΩY y)
  refine {
    form := LinearMap.mk₂ ℝ (fun v w => (⟨W v (Complex.I • w),W v w⟩ : ℂ))
      (by intros; apply Complex.ext <;> simp)
      (by intros; apply Complex.ext <;> simp)
      (by intros; apply Complex.ext <;> simp [smul_add])
      (by intros; apply Complex.ext <;> simp [smul_comm Complex.I (_ : ℝ)])
    linear_I := ?_
    symm := ?_
    pos := fun v hv => (baseMetric ΩY hY).pos y v hv }
  · intro v w
    change (⟨W v (Complex.I • Complex.I • w),W v (Complex.I • w)⟩ : ℂ) =
      Complex.I * ⟨W v (Complex.I • w),W v w⟩
    apply Complex.ext <;> simp [smul_smul]
  · intro v w
    have hs : W v (Complex.I • w) = W w (Complex.I • v) := (baseMetric ΩY hY).symm y v w
    have ha : W v w = -W w v := swap_two _ _ _
    apply Complex.ext <;> simp [hs,ha]

def targetModel (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY) (y : Y) :
    Graphs.Hermitian.Model (targetMetric hY y) (Module.finrank ℝ E / 2) :=
  Classical.choice ((targetMetric hY y).model_nonempty (by
    intro v
    change Complex.I • Complex.I • v = -v
    simp [smul_smul]))

local notation "U" => EuclideanSpace ℂ (Fin (Module.finrank ℝ E / 2))

theorem target_isometry (y : Y) (v w : U) :
    let L := (targetModel hY y).toEuclidean
    Global.val ΩY y ![L.symm v,L.symm w] = (inner ℂ v w).im := by
  let L := (targetModel hY y).toEuclidean
  have h := (targetModel hY y).isometric (L.symm v) (L.symm w)
  change inner ℂ (L (L.symm v)) (L (L.symm w)) = _ at h
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  exact congrArg Complex.im h.symm

variable (π : M → S) (u : M → Y)

/-- Horizontal lifts of dπ and the vertical inclusion in unitary coordinates. -/
def graphPair (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (π : M → S) (u : M → Y) (x : M) (a : ℂ) : LiftPair U (ℂ × E) where
  V := (productConnection S Y E).lift (graph π u x) (Global.D ℂ ℂ π x a)
  W := (productConnection S Y E).lift (graph π u x) (Global.D ℂ ℂ π x (Complex.I • a))
  ι := (LinearMap.inr ℝ ℂ E).comp (targetModel hY (u x)).toEuclidean.symm.toLinearMap
  «ω» := bilinear (Global.val (productForm S ΩY) (graph π u x))
  alt := bilinear_isAlt _
  res v w := by
    let L := (targetModel hY (u x)).toEuclidean
    exact (productForm_apply ΩY (graph π u x) (0,L.symm v) (0,L.symm w)).trans
      (target_isometry hY (u x) v w)
  left v := product_horizontal ΩY (graph π u x) _ _
  right v := product_horizontal ΩY (graph π u x) _ _

def graphComponents (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (u : M → Y) (x : M) (a : ℂ) : Components U :=
  let L := (targetModel hY (u x)).toEuclidean
  let c := coefficients (E := E) u x a
  ⟨L c.p,L c.q,0,0⟩

theorem graphComponents_higgs (x : M) (a : ℂ) :
    (graphComponents hY u x a).IsHiggs ↔ (coefficients (E := E) u x a).IsHiggs := by
  let L := (targetModel hY (u x)).toEuclidean
  have hz (v : E) : L v = 0 ↔ v = 0 := (map_eq_zero_iff L L.injective)
  exact and_congr (hz _) (iff_of_true rfl rfl)

theorem graphComponents_flat (x : M) (a : ℂ) :
    (graphComponents hY u x a).IsFlat ↔ (coefficients (E := E) u x a).IsFlat := by
  let L := (targetModel hY (u x)).toEuclidean
  have hz (v : E) : L v = 0 ↔ v = 0 := (map_eq_zero_iff L L.injective)
  exact and_congr (hz _) (hz _)

theorem graph_split (x : M) (a : ℂ) :
    let c := graphComponents hY u x a
    let L := (targetModel hY (u x)).toEuclidean
    L.symm (c.p + c.q) = D (E := E) u x a ∧
      L.symm (Complex.I • (c.p - c.q)) = D (E := E) u x (Complex.I • a) := by
  let L := (targetModel hY (u x)).toEuclidean
  let c := coefficients (E := E) u x a
  change L.symm (L c.p + L c.q) = _ ∧ L.symm (Complex.I • (L c.p - L c.q)) = _
  rw [← map_add,← map_sub,LinearEquiv.symm_apply_apply]
  have hr (v : E) : L (Complex.I • v) = Complex.I • L v := (targetModel hY (u x)).complex v
  rw [← hr,LinearEquiv.symm_apply_apply]
  refine ⟨split u x a,?_⟩
  have h : c.p - c.q = -(Complex.I • D (E := E) u x (Complex.I • a)) := by
    dsimp [c,coefficients]
    module
  rw [h,smul_neg,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,neg_neg]

/-- The two real tangent vectors of the graph are reconstructed by the
same lift pair and coefficients as in the combined degree. -/
theorem graph_tangent (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) (x : M) (a : ℂ) :
    let R := graphPair hY π u x a
    let c := graphComponents hY u x a
    let A := Global.D ℂ (ℂ × E) (graph π u) x
    R.V + R.ι (c.p + c.q) = A a ∧
      R.W + R.ι (Complex.I • (c.p - c.q)) = A (Complex.I • a) := by
  have h (b : ℂ) : Global.D ℂ (ℂ × E) (graph π u) x b =
      (Global.D ℂ ℂ π x b,D (E := E) u x b) := by
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    exact DFunLike.congr_fun (mfderiv_prodMk (hπ x) (hu x)) b
  let L := (targetModel hY (u x)).toEuclidean
  let c := graphComponents hY u x a
  change (Global.D ℂ ℂ π x a,0) + (0,L.symm (c.p + c.q)) = _ ∧
    (Global.D ℂ ℂ π x (Complex.I • a),0) + (0,L.symm (Complex.I • (c.p - c.q))) = _
  have hs := graph_split hY u x a
  rw [h,h,hs.1,hs.2]
  simp [Prod.mk_add_mk]

theorem graph_pull (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) (x : M) (a : ℂ) :
    let R := graphPair hY π u x a
    let c := graphComponents hY u x a
    R.pull c.p c.q = Global.val (Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY)) x
      ![a,Complex.I • a] := by
  dsimp only [LiftPair.pull]
  have ht := graph_tangent hY π u hπ hu x a
  rw [ht.1,ht.2,Global.val_pull]
  rfl

variable [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Ω : Subfibrations.TwoForm ℂ M} (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)

local instance productSourceReal : IsManifold 𝓘(ℝ,ℂ) ∞ M := realBaseSmooth ℂ M

/-- The degree in Definition 5.22, using the zero relative tangent space,
the actual horizontal derivatives and the zero basic form. -/
def productDegree (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)
    (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY) (π : M → S) (u : M → Y)
    (e : M → Module.Basis (Fin 1) ℂ ℂ) : ℝ :=
  Frame.combinedDegree (E := fun _ : M => U) (T := fun _ => ℂ × E)
    (fun x i => graphComponents hY u x (e x i)) (fun _ => ⊥)
    (fun x i => graphPair hY π u x (e x i)) 0 (wedgeVolume Ω hΩ)

theorem productDegree_eq (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u)
    {e : M → Module.Basis (Fin 1) ℂ ℂ} (he : Unitary Ω e) :
    productDegree hΩ hY π u e =
      curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY)) := by
  let τ := Subfibrations.pullTwo ℂ (graph π u) (productForm S ΩY)
  have aux {n : ℕ} (hn : n = Module.finrank ℂ ℂ)
      (b : M → Module.Basis (Fin n) ℂ ℂ) (hb : Unitary Ω b) :
      curveIntegral Ω hΩ τ = degree (wedgeVolume Ω hΩ) b (fun x a c => Global.val τ x ![a,c]) := by
    subst n
    exact wedgeDegree_in_unitary_frame hΩ (by simp) b hb
      (fun x => bilinear (Global.val τ x)) (fun _ => bilinear_isAlt _)
  rw [productDegree,Frame.combinedDegree_bot,aux (by simp) e he]
  unfold Frame.sectionDegree degree
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [contraction,Fin.sum_univ_one,Pi.zero_apply,sub_zero]
  exact congrArg (fun r : ℝ => r / (↑(1 : ℕ) : ℝ)) (graph_pull hY π u hπ hu x (e x 0))

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The combined degree and the two geometric tests, in every unitary
frame on the source curve. The right hand side contains no regularity
assumptions about the pointwise frames or the integrated trace. -/
theorem combined_example528 (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    {e : M → Module.Basis (Fin 1) ℂ ℂ} (he : Unitary Ω e) :
    let d := productDegree hΩ hY π u e
    let hg := ∀ x a, (graphComponents hY u x a).IsHiggs
    let hf := ∀ x a, (graphComponents hY u x a).IsFlat
    d = curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ u ΩY) ∧
    (hg ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u) ∧ (hf ↔ ∀ x y, u x = u y) ∧
    (hg → 0 ≤ d ∧ (d = 0 ↔ ∀ x y, u x = u y)) ∧ (hf ↔ hg ∧ d = 0) := by
  have hr := (Suspension.real_smooth hπ).mdifferentiable (by simp)
  dsimp only
  rw [productDegree_eq hY π u hΩ hr (hu.mdifferentiable (by simp)) he]
  simp only [graphComponents_higgs,graphComponents_flat]
  exact global_example528 hΩ hY π hπ u hu

end NonlinearBKNMorphism.Subexamples.MultiSection
