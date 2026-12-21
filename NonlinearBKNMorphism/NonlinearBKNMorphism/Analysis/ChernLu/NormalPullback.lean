import NonlinearBKNMorphism.Analysis.ChernLu.NormalSection

/-!
# The relative two-form of the suspension

Local pullbacks of the fiber metric agree on overlaps. Their
pullback to the base along a holomorphic section is computed by its
vertical differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate
universe u v w

section Restrict

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

theorem real_derivative {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) (v : E) :
    D E F f x v = mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x v := by
  let g := chartAt F (f x) ∘ f ∘ (chartAt E x).symm
  let p := chartAt E x x
  have hw : DifferentiableWithinAt ℂ g (Set.range (id : E → E)) p :=
    hf.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  have hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := by
    rw [mdifferentiableAt_iff]
    refine ⟨hf.continuousAt,?_⟩
    change DifferentiableWithinAt ℝ g (Set.range (id : E → E)) p
    rw [Set.range_id, differentiableWithinAt_univ]
    exact hw.restrictScalars ℝ
  unfold D mfderiv
  rw [ite_eq_left hr, ite_eq_left hf]
  change fderivWithin ℝ g (Set.range (id : E → E)) p v =
    fderivWithin ℂ g (Set.range (id : E → E)) p v
  rw [Set.range_id, fderivWithin_univ, fderivWithin_univ, (hw.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

end Restrict

section Isometry
variable {Γ : Type*} [Group Γ] {Y : ComplexManifold.{u}} [MulAction Γ Y.carrier]
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)
    (hi : Isometric Γ Y η)

include hη in
private theorem polarize (y : Y.carrier) (r b : Y.model) :
    let q := fun v : Y.model => val η y ![v,I • v]
    val η y ![r,b] = (q (I • r + b) - q (I • r) - q b) / 2 := by
  let _ := Graphs.realBaseSmooth Y.model Y.carrier
  let m := baseMetric η hη
  change _ = (m.form y (I • r + b) (I • r + b) - m.form y (I • r) (I • r) -
    m.form y b b) / 2
  rw [map_add (m.form y), LinearMap.add_apply, map_add, map_add, m.symm y b (I • r)]
  have h : m.form y (I • r) b = val η y ![r,b] := baseMetric_form η hη y r b
  rw [h]
  ring

include hη hi in
theorem preserve_form (γ : Γ) (y : Y.carrier) (r b : Y.model) :
    let L : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun z : Y.carrier => γ • z) y
    val η (γ • y) ![L r,L b] = val η y ![r,b] := by
  intro L
  have he (v : Y.model) : val η (γ • y) ![L v,I • L v] = val η y ![v,I • v] :=
    hi.metric γ y v
  rw [polarize η hη (γ • y), polarize η hη y]
  dsimp only
  rw [← map_smul L, ← map_add L, he, he, he]

end Isometry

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

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)

def totalForm : Subfibrations.TwoForm (B × V) X :=
  fun x => Subfibrations.pullTwo (B × V) (A.read (A.onto (f x)).choose) η x

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] [ContinuousConstSMul Γ P.carrier]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem read_hol (p : P.carrier) (x : X) (hx : f x = A.π p) :
    MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,Y.model) (A.read p) x := by
  obtain ⟨y,rfl⟩ : ∃ y, A.display p y = x := ⟨_, A.display_read p x hx⟩
  exact C.coordinate p y

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include C H in
theorem read_near (γ : Γ) (p : P.carrier) (x : X) (hx : f x = A.π p) :
    A.read (γ • p) =ᶠ[𝓝 x] (fun y : Y.carrier => γ • y) ∘ A.read p := by
  have ht : Tendsto (C.branch p) (𝓝 (A.π p)) (𝓝 p) := by
    simpa only [C.center] using (C.local_inverse p).continuousAt.tendsto
  have hf : Tendsto f (𝓝 x) (𝓝 (A.π p)) := hx ▸ H.smoothProjection.continuous.continuousAt.tendsto
  have h := ht.comp hf
  have hh := (continuous_const_smul γ).continuousAt.tendsto.comp h
  filter_upwards [h.eventually (A.inverse p), hh.eventually (A.inverse (γ • p)),
    hf.eventually (C.right p)] with z h₁ h₂ hz
  let q := C.branch p (f z)
  let y := A.read q z
  have he : A.display q y = z := A.display_read q _ hz.symm
  change A.read (γ • p) z = γ • A.read p z
  rw [← he, show A.read p (A.display q y) = y from h₁ y, ← A.orbit γ q y]
  exact h₂ _

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] in
include C H hη hi in
theorem totalForm_read (p : P.carrier) (x : X) (hx : f x = A.π p) (v w : B × V) :
    val (totalForm A η (B := B) (V := V)) x ![v,w] =
      val η (A.read p x) ![D (B × V) Y.model (A.read p) x v,D (B × V) Y.model (A.read p) x w] := by
  let q := (A.onto (f x)).choose
  have hqp : A.π p = A.π q := hx.symm.trans (A.onto (f x)).choose_spec.symm
  change Subfibrations.pullTwo (B × V) (A.read q) η x ![v,w] = _
  obtain ⟨γ,hγ⟩ := A.transitive p q hqp
  rw [← hγ]
  refine (val_pull (A.read (γ • p)) η x v w).trans ?_
  have he := read_near A H C γ p x hx
  have h : A.read (γ • p) x = γ • A.read p x := he.self_of_nhds
  have e := he.mfderiv_eq (I := 𝓘(ℂ,B × V)) (I' := 𝓘(ℂ,Y.model))
  have hp := read_hol A C p x hx
  have hq := read_hol A C (γ • p) x (hx.trans (A.invariant γ p).symm)
  rw [mfderiv_comp _ (hi.hol γ _) hp] at e
  let L : Y.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
    (fun z : Y.carrier => γ • z) (A.read p x)
  have hd (b : B × V) : D (B × V) Y.model (A.read (γ • p)) x b =
      L (D (B × V) Y.model (A.read p) x b) := by
    rw [real_derivative hq, real_derivative hp]
    exact DFunLike.congr_fun e b
  change val η (A.read (γ • p) x) ![D (B × V) Y.model (A.read (γ • p)) x v,
    D (B × V) Y.model (A.read (γ • p)) x w] = _
  rw [h, hd, hd]
  exact preserve_form η hη hi γ _ _ _

include C hH hη hi in
theorem section_form (p : P.carrier) (b : B) :
    val (Subfibrations.pullTwo B u.val.map (totalForm A η (B := B) (V := V))) (A.π p) ![b,I • b] =
      pull A H u η p b := by
  let x := u.val.map (A.π p)
  have hx : f x = A.π p := u.val.right (A.π p)
  have hp := read_hol A C p x hx
  have e (w : B) :
      D (B × V) Y.model (A.read p) x (D B (B × V) u.val.map (A.π p) w) =
        A.column H u.val p w := by
    rw [real_derivative hp, real_derivative (u.property _),
      ← sheet_derivative A H C hH u p w]
    exact (DFunLike.congr_fun (mfderiv_comp (A.π p)
      (f := u.val.map) hp (u.property _)) w).symm
  refine (val_pull u.val.map (totalForm A η (B := B) (V := V)) (A.π p) b (I • b)).trans ?_
  refine (totalForm_read A H C η hη hi p x hx _ _).trans ?_
  rw [e,e,A.column_linear H C hH u p I b]
  rfl

/-- The trace and Hermitian order bounds on the actual pullback. -/
def FormBound (K : ℝ) : Prop :=
  let α := Subfibrations.pullTwo B u.val.map (totalForm A η (B := B) (V := V))
  ∀ s : S, (∑ i, val α s ![unitaryFrame Ω hΩ s i,I • unitaryFrame Ω hΩ s i]) ≤ K ∧
    ∀ v : B, 0 ≤ val α s ![v,I • v] ∧ val α s ![v,I • v] ≤ K * val Ω s ![v,I • v]

include C hH hη hi in
theorem form_bound {K : ℝ}
    (h : ∀ p : P.carrier, (∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i)) ≤ K ∧
      ∀ v : B, 0 ≤ pull A H u η p v ∧ pull A H u η p v ≤ K * val Ω (A.π p) ![v,I • v]) :
    FormBound A u Ω hΩ η K := by
  intro s
  obtain ⟨p,rfl⟩ := A.onto s
  simp only [section_form A H C hH u η hη hi]
  exact h p

end NonlinearBKNMorphism.ChernLu.Normal

