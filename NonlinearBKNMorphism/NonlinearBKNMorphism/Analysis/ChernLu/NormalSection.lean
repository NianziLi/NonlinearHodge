import NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# The relative Schwarz estimates in a suspension

The columns recover the differential of the actual holomorphic
section. Its squared norm in the fiber is independent of the lift,
so both inequalities can be read as inequalities of the given forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff
open private interleave_sum from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

universe u v w
section Unitary

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

abbrev Model (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ B))

def unitary (s : S) : B ≃L[ℂ] Model B :=
  (unitaryFrame Ω hΩ s).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (Module.finrank ℂ B) => ℂ)).symm

theorem form_norm (s : S) (b : B) :
    Coupling.Global.val Ω s ![b,I • b] = ∑ i, ‖(unitaryFrame Ω hΩ s).repr b i‖ ^ 2 := by
  let _ := Graphs.realBaseSmooth B S
  change (baseMetric Ω hΩ).form s b b = _
  rw [metric_coordinates hΩ (unitaryFrame_spec Ω hΩ) s b b,
    interleave_sum _ _ (fun L : B →ₗ[ℝ] ℝ => L b * L b)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

theorem unitary_norm (s : S) (b : B) :
    ‖unitary Ω hΩ s b‖ ^ 2 = Coupling.Global.val Ω s ![b,I • b] := by
  rw [PiLp.norm_sq_eq_of_L2, form_norm Ω hΩ]
  rfl

end Unitary

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

def sheet (p : P.carrier) : S → Y.carrier := A.read p ∘ u.val.map

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem sheet_hol (p : P.carrier) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) (A.π p) := by
  refine MDifferentiableAt.comp _ ?_ (u.property _)
  rw [← A.display_read p _ (u.val.right _)]
  exact C.coordinate p _

include C hH in
theorem sheet_derivative (p : P.carrier) (b : B) :
    mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) (A.π p) b = A.column H u.val p b := by
  obtain ⟨v,rfl⟩ := A.projection_surjective C p b
  have he : (A.holomorphicEquiv C u).val =ᶠ[𝓝 p] sheet A u p ∘ A.π := by
    filter_upwards [A.inverse p] with q hq
    exact ((congrArg (A.read p) (A.lift_apply ⟨u.val.map, u.val.right⟩ q).symm).trans (hq _)).symm
  have e := he.mfderiv_eq (I := 𝓘(ℂ,P.model)) (I' := 𝓘(ℂ,Y.model))
  rw [mfderiv_comp p (sheet_hol A C u p) (C.projection p)] at e
  exact (DFunLike.congr_fun e v).symm.trans (A.lift_derivative H C hH u p v)

/-- Holomorphic isometries of the fiber. -/
structure Isometric (Γ : Type*) [Group Γ] (Y : ComplexManifold.{u})
    [MulAction Γ Y.carrier] (η : Subfibrations.TwoForm Y.model Y.carrier) : Prop where
  hol : ∀ γ : Γ, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun y : Y.carrier => γ • y)
  metric : ∀ (γ : Γ) y (r : Y.model),
    let L : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun z : Y.carrier => γ • z) y
    Coupling.Global.val η (γ • y) ![L r,I • L r] = Coupling.Global.val η y ![r,I • r]

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem sheet_equivariant (γ : Γ) (p : P.carrier) :
    sheet A u (γ • p) =ᶠ[𝓝 (A.π p)] (fun y : Y.carrier => γ • y) ∘ sheet A u p := by
  have h : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  have hh := (continuous_const_smul γ).continuousAt.tendsto.comp h
  filter_upwards [h.eventually (A.inverse p), hh.eventually (A.inverse (γ • p)),
    C.right p] with s h₁ h₂ hs
  let q := C.branch p s
  let y := A.read q (u.val.map s)
  have he : A.display q y = u.val.map s :=
    A.display_read q _ ((u.val.right s).trans hs.symm)
  change A.read (γ • p) (u.val.map s) = γ • A.read p (u.val.map s)
  rw [← he, h₁ y, ← A.orbit γ q y]
  exact h₂ _

include C hH hi in
theorem column_equivariant (γ : Γ) (p : P.carrier) (b : B) :
    A.column H u.val (γ • p) b = mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => γ • y) (sheet A u p (A.π p)) (A.column H u.val p b) := by
  have he := (sheet_equivariant A C u γ p).mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,Y.model))
  rw [mfderiv_comp _ (hi.hol γ _) (sheet_hol A C u p)] at he
  rw [← sheet_derivative A H C hH, ← sheet_derivative A H C hH, A.invariant]
  exact DFunLike.congr_fun he b

/-- The fiber form applied to the vertical derivative of the section. -/
def pull (p : P.carrier) (b : B) : ℝ :=
  let r := A.column H u.val p b
  Coupling.Global.val η (sheet A u p (A.π p)) ![r,I • r]

include C hH hi in
theorem pull_invariant (p q : P.carrier) (h : A.π p = A.π q) (b : B) :
    pull A H u η p b = pull A H u η q b := by
  obtain ⟨γ,rfl⟩ := A.transitive p q h
  have hq : sheet A u (γ • p) (A.π (γ • p)) = γ • sheet A u p (A.π p) :=
    (A.holomorphicEquiv C u).property γ p
  unfold pull
  rw [column_equivariant A H C hH u η hi γ p b,hq]
  exact (hi.metric γ _ _).symm

/-- Centered chart coordinates in the metric-normalized fiber model. -/
def coordinate (p : P.carrier) : B → Model Y.model :=
  let y := sheet A u p (A.π p)
  unitary η hη y ∘ chartAt Y.model y ∘ sheet A u p ∘ (chartAt B (A.π p)).symm

omit [ContinuousConstSMul Γ P.carrier] in
include C hH in
theorem coordinate_derivative (p : P.carrier) (b : B) :
    dir (coordinate A u η hη p) b (chartAt B (A.π p) (A.π p)) =
      unitary η hη (sheet A u p (A.π p)) (A.column H u.val p b) := by
  let y := sheet A u p (A.π p)
  let g := chartAt Y.model y ∘ sheet A u p ∘ (chartAt B (A.π p)).symm
  let z := chartAt B (A.π p) (A.π p)
  have h := sheet_hol A C u p
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : B → B)) z :=
    h.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  have hc := (unitary η hη y).hasFDerivAt.comp z hw.hasFDerivAt
  rw [← sheet_derivative A H C hH]
  unfold mfderiv
  rw [ite_eq_left h]
  change fderiv ℝ (unitary η hη y ∘ g) z b =
    unitary η hη y (fderivWithin ℂ g (Set.range (id : B → B)) z b)
  rw [Set.range_id, fderivWithin_univ, (hc.restrictScalars ℝ).fderiv]
  rfl

/-- It suffices to realize each germ on one sheet, without any
prescribed global choice or any identification on the other sheets. -/
def Expresses (a : Atlas (unitaryFrame Ω hΩ) (Model Y.model)) : Prop :=
  ∀ s, ∃ p, A.π p = s ∧ (a.localMetric s).u =ᶠ[𝓝 (chartAt B s s)] coordinate A u η hη p

variable {a : Atlas (unitaryFrame Ω hΩ) (Model Y.model)}
    (ha : Expresses A u Ω hΩ η hη a)

include C hH hi ha in
theorem pull_eq (p : P.carrier) (b : B) :
    pull A H u η p b = ‖∑ i, (unitaryFrame Ω hΩ (A.π p)).repr b i • a.v (A.π p) i‖ ^ 2 := by
  suffices h : ∀ s, ∀ q, A.π q = s → pull A H u η q b =
      ‖∑ i, (unitaryFrame Ω hΩ s).repr b i • a.v s i‖ ^ 2 from h _ p rfl
  intro s q hq
  obtain ⟨r,rfl,he⟩ := ha s
  let e := unitaryFrame Ω hΩ (A.π r)
  let U := unitary η hη (sheet A u r (A.π r))
  let L := U.toLinearEquiv.toLinearMap.comp (A.complexColumn H C hH u r)
  have hv (i) : a.v (A.π r) i = L (e i) := by
    rw [Atlas.v, ← a.columns, dir, he.fderiv_eq]
    exact coordinate_derivative A H C hH u η hη r (e i)
  rw [pull_invariant A H C hH u η hi q r hq b]
  simp only [hv]
  change _ = ‖∑ i, e.repr b i • L (e i)‖ ^ 2
  simp only [← map_smul L, ← map_sum, e.sum_repr]
  exact (unitary_norm η hη _ _).symm

include C hH hi ha in
theorem pull_trace (p : P.carrier) :
    ∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i) = Schwarz.energy a.v (A.π p) := by
  classical
  simp [Schwarz.energy, pull_eq A H C hH u Ω hΩ η hη hi ha, Finsupp.single_apply]

omit [ContinuousConstSMul Γ P.carrier] in
include C hH in
/-- Flatness is a local condition, so connectedness of the cover is
unnecessary until one asks for the fixed-point correspondence. -/
theorem flat_of_columns (h : ∀ s, ∃ p, A.π p = s ∧ ∀ b, A.column H u.val p b = 0) :
    IsFlat u.val H := by
  rw [isFlat_iff]
  intro s b
  obtain ⟨p,rfl,hp⟩ := h s
  obtain ⟨v,rfl⟩ := A.projection_surjective C p b
  let g := (A.holomorphicEquiv C u).val
  have hg : mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,Y.model) g p = 0 := by
    apply ContinuousLinearMap.ext
    exact fun w => (A.lift_derivative H C hH u p w).trans (hp _)
  let I₁ := 𝓘(ℂ,P.model)
  let I₂ := 𝓘(ℂ,Y.model)
  have hd : MDifferentiableAt I₁ I₁ (fun q => q) p := mdifferentiableAt_id
  have hk : MDifferentiableAt I₁ I₂ (fun _ => g p) p := mdifferentiableAt_const
  have he : u.val.map ∘ A.π = Function.uncurry A.display ∘ (fun q => (q,g q)) :=
    funext fun q => (A.lift_apply ⟨u.val.map,u.val.right⟩ q).symm
  have h₁ := mfderiv_comp p (u.property (A.π p)) (C.projection p)
  have h₂ := mfderiv_comp p (f := fun q => (q,g p)) (C.product (p,g p)) (hd.prodMk hk)
  rw [he, mfderiv_comp p (f := fun q => (q,g q)) (C.product (p,g p))
    (hd.prodMk (g.holomorphic p)), mfderiv_prodMk hd (g.holomorphic p), hg] at h₁
  rw [mfderiv_prodMk hd hk, mfderiv_const] at h₂
  rw [Suspension.du_eq]
  exact ((DFunLike.congr_fun (h₁.symm.trans h₂.symm) v).trans (hH p (g p) v)).trans
    (congrArg (fun x => H.lift x (mfderiv 𝓘(ℂ,P.model) 𝓘(ℂ,B) A.π p v)) (congrFun he p).symm)

omit [ContinuousConstSMul Γ P.carrier] in
include C hH ha in
theorem flat_of_zero (h : ∀ s i, a.v s i = 0) : IsFlat u.val H := by
  apply flat_of_columns A H C hH u
  intro s
  obtain ⟨p,rfl,he⟩ := ha s
  refine ⟨p,rfl,?_⟩
  have hz : A.complexColumn H C hH u p = 0 := by
    apply (unitaryFrame Ω hΩ (A.π p)).ext
    intro i
    have hi' := h (A.π p) i
    rw [Atlas.v, ← a.columns, dir, he.fderiv_eq] at hi'
    apply (unitary η hη (sheet A u p (A.π p))).injective
    refine (coordinate_derivative A H C hH u η hη p _).symm.trans (hi'.trans ?_)
    exact (map_zero _).symm
  exact fun b => DFunLike.congr_fun hz b

include C hH hi ha in
theorem estimates {K : ℝ} (h : Schwarz.TraceAndForm a.v K) (p : P.carrier) :
    (∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i)) ≤ K ∧
    ∀ b : B, 0 ≤ pull A H u η p b ∧
      pull A H u η p b ≤ K * Coupling.Global.val Ω (A.π p) ![b,I • b] := by
  rw [pull_trace A H C hH u Ω hΩ η hη hi ha p]
  refine ⟨(h _).1,fun b => ?_⟩
  rw [pull_eq A H C hH u Ω hΩ η hη hi ha p, form_norm Ω hΩ]
  exact (h _).2 _

variable {μ κ : ℝ}

include C hH hi ha in
/-- The two estimates of Theorem 3.19 on every lift and every real
tangent vector. The vanishing statement uses the given connection. -/
theorem relative_schwarz (hM : CompactSpace S ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : ∀ p, Frame.LowerBound (a.cotangent p) (-μ))
    (hk : 0 < κ) (hc : ∀ p r b, κ * ‖r‖ ^ 2 * ‖b‖ ^ 2 ≤ a.fiber p r b) :
    (∀ p : P.carrier, (∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i)) ≤ κ⁻¹ * μ ∧
      ∀ b : B, 0 ≤ pull A H u η p b ∧
        pull A H u η p b ≤ κ⁻¹ * μ * Coupling.Global.val Ω (A.π p) ![b,I • b]) ∧
      (μ = 0 → IsFlat u.val H) := by
  let _ := Suspension.realCharts B S
  obtain ⟨h,hz⟩ := a.schwarz hM hm hb hk hc
  exact ⟨estimates A H C hH u Ω hΩ η hη hi ha h,
    fun e => flat_of_zero A H C hH u Ω hΩ η hη ha (hz e)⟩

omit [ContinuousConstSMul Γ P.carrier] in
include C hH ha in
theorem relative_flat (hM : CompactSpace S) (T : S → Schwarz.KahlerTensor (Model Y.model))
    (hT : ∀ p r b, a.fiber p r b = 2 * (T p).K r b)
    (hm : 0 ≤ μ) (hb : ∀ p, Frame.LowerBound (a.cotangent p) μ)
    (hk : 0 ≤ κ) (hc : ∀ p r, κ * ‖r‖ ^ 4 ≤ (T p).K r r)
    (hpos : 0 < μ + κ) : IsFlat u.val H := by
  let _ := Suspension.realCharts B S
  exact flat_of_zero A H C hH u Ω hΩ η hη ha (a.flat hM T hT hm hb hk hc hpos)

section Correspondence

variable [PreconnectedSpace P.carrier]

/-- Evaluation and descent give inverse maps in Corollary 3.22. -/
def fixedPoints (hH : A.Parallel H) (hM : CompactSpace S)
    (hm : 0 ≤ μ) (hk : 0 ≤ κ) (hpos : 0 < μ + κ)
    (h : ∀ u : Suspension.HolomorphicSections B V f,
      ∃ (a : Atlas (unitaryFrame Ω hΩ) (Model Y.model)) (T : S → Schwarz.KahlerTensor (Model Y.model)),
      Expresses A u Ω hΩ η hη a ∧ (∀ p, Frame.LowerBound (a.cotangent p) μ) ∧
      (∀ p r b, a.fiber p r b = 2 * (T p).K r b) ∧
      (∀ p r, κ * ‖r‖ ^ 4 ≤ (T p).K r r))
    (p₀ : P.carrier) :
    Suspension.HolomorphicSections B V f ≃ MulAction.fixedPoints Γ Y.carrier := by
  have hflat (s : Suspension.HolomorphicSections B V f) : IsFlat s.val H := by
    obtain ⟨a,T,h₁,h₂,h₃,h₄⟩ := h s
    exact relative_flat A H C hH s Ω hΩ η hη h₁ hM T h₃ hm h₂ hk h₄ hpos
  let e : Suspension.HolomorphicSections B V f ≃
      {s : Suspension.HolomorphicSections B V f // IsFlat s.val H} :=
    { toFun := fun s => ⟨s,hflat s⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (A.flatSectionsEquivFixed H C hH p₀)

end Correspondence

end NonlinearBKNMorphism.ChernLu.Normal

