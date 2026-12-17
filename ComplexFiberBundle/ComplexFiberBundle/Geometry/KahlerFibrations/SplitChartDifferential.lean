import ComplexFiberBundle.Geometry.Energy.TangentSymplecticConnection
import ComplexFiberBundle.Geometry.HolomorphicConnections.ComplexConnections
import ComplexFiberBundle.Geometry.DolbeaultOperators.VerticalFrameAlgebra
import Mathlib.Tactic.Linarith

/-! Li–Sheng, arXiv:2602.13838v3, §4, Example 4.16, near
`CNCSBracket_eq`. This is the pointwise change of coordinates used in
transporting the vertical, horizontal and conjugate vertical spaces.
The submersion chart supplies the native orthogonal lift. The independent
holomorphic chart may mix the fiber and base coordinates. -/

noncomputable section

open Filter
open scoped Manifold Topology
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.RelativeSymplectic
open NzLean.ComplexGeometry.AdaptedLifts (TVec)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.SplitChartDifferential

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-- Conjugation in the two type summands of the complexification. -/
def splitConjugation {E : Type*} (z : SplitComplexification E) :
    SplitComplexification E :=
  (ofConj z.2, toConj z.1)

/-- The copy of a set of holomorphic vectors in the first summand. -/
def holAxis {E : Type*} [AddCommGroup E] (s : Set E) :
    Set (SplitComplexification E) :=
  {z | z.1 ∈ s ∧ z.2 = 0}

/-- The conjugate copy of a set in the second summand. -/
def barAxis {E : Type*} [AddCommGroup E] (s : Set E) :
    Set (SplitComplexification E) :=
  {z | z.1 = 0 ∧ ofConj z.2 ∈ s}

section Linear

variable {E Y : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Y] [Module ℂ Y]

/-- Extend a complex-linear isomorphism to both summands using the
conjugate scalar action on the second summand. -/
def splitEquiv (D : E ≃ₗ[ℂ] Y) :
    SplitComplexification E ≃ₗ[ℂ] SplitComplexification Y where
  toLinearMap := ComplexConnections.projection D.toLinearMap
  invFun := ComplexConnections.projection D.symm.toLinearMap
  left_inv z := by
    apply Prod.ext
    · exact D.symm_apply_apply z.1
    · exact congrArg (@toConj E) (D.symm_apply_apply (ofConj z.2))
  right_inv z := by
    apply Prod.ext
    · exact D.apply_symm_apply z.1
    · exact congrArg (@toConj Y) (D.apply_symm_apply (ofConj z.2))

private theorem image_eq_of_iff (D : E ≃ₗ[ℂ] Y) {s : Set E} {t : Set Y}
    (h : ∀ v : E, D v ∈ t ↔ v ∈ s) : D '' s = t := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (h v).mpr hv
  · intro hy
    refine ⟨D.symm y, ?_, D.apply_symm_apply y⟩
    apply (h (D.symm y)).mp
    rw [D.apply_symm_apply]
    exact hy

private theorem axis_images (D : E ≃ₗ[ℂ] Y) (s : Set E) (t : Set Y)
    (h : ∀ v : E, D v ∈ t ↔ v ∈ s) :
    (splitEquiv D) '' holAxis s = holAxis t ∧
    (splitEquiv D) '' barAxis s = barAxis t := by
  have hz (v : E) : D v = 0 ↔ v = 0 := by
    constructor
    · intro h0
      exact D.injective (h0.trans (map_zero D).symm)
    · intro h0
      rw [h0, map_zero]
  constructor
  · apply image_eq_of_iff (splitEquiv D)
    intro z
    change (D z.1 ∈ t ∧ D (ofConj z.2) = 0) ↔
      (z.1 ∈ s ∧ ofConj z.2 = 0)
    exact and_congr (h _) (hz _)
  · apply image_eq_of_iff (splitEquiv D)
    intro z
    change (D z.1 = 0 ∧ D (ofConj z.2) ∈ t) ↔
      (z.1 = 0 ∧ ofConj z.2 ∈ s)
    exact and_congr (hz _) (h _)

/-- Evaluation of the complexification of a real bilinear form on
`(u - i Ju)/2` and `(v + i Jv)/2`, in that order. -/
def mixedValue (w : E → E → ℝ) (u v : E) : ℂ :=
  ⟨(w u v + w (Complex.I • u) (Complex.I • v)) / 4,
    (w u (Complex.I • v) - w (Complex.I • u) v) / 4⟩

/-- Orthogonality to the conjugates of all vectors in the given set. -/
def mixedOrthogonal (w : E → E → ℝ) (s : Set E) : Set E :=
  {u | ∀ v ∈ s, mixedValue w u v = 0}

private theorem mixed_transport (D : E ≃ₗ[ℂ] Y) (s : Set E) (t : Set Y)
    (w : E → E → ℝ) (W : Y → Y → ℝ)
    (h : ∀ v : E, D v ∈ t ↔ v ∈ s)
    (pull : ∀ u v : E, W (D u) (D v) = w u v) (u : E) :
    D u ∈ mixedOrthogonal W t ↔ u ∈ mixedOrthogonal w s := by
  have hm (b r : E) : mixedValue W (D b) (D r) = mixedValue w b r := by
    unfold mixedValue
    rw [← map_smul D Complex.I b, ← map_smul D Complex.I r]
    simp only [pull]
  change (∀ y ∈ t, mixedValue W (D u) y = 0) ↔
    ∀ v ∈ s, mixedValue w u v = 0
  constructor
  · intro hu v hv
    rw [← hm u v]
    exact hu (D v) ((h v).mpr hv)
  · intro hu y hy
    obtain ⟨v, rfl⟩ := D.surjective y
    rw [hm u v]
    exact hu v ((h v).mp hy)

end Linear

local instance realScalars {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] :
    NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z

variable {X S E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace B S]

/-- The real manifold differential in the underlying real models. -/
def realDifferential (f : X → S) (x : X) : E →L[ℝ] B :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) f x

/-- The real and complex self models have the same chart expressions.
The complex Fréchet remainder estimate therefore gives the real one. -/
theorem realDifferential_apply {f : X → S} {x : X}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, B) f x) (u : E) :
    realDifferential (E := E) (B := B) f x u =
      realProjection (E := E) (B := B) f x u := by
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, B) f x
      (realProjection (E := E) (B := B) f x) := by
    have hc := h.hasMFDerivAt
    refine ⟨hc.1, ?_⟩
    have hd := hc.2
    have full : Set.range (𝓘(ℂ, E) : E → E) = Set.univ := by
      apply Set.ext
      intro v
      exact ⟨fun _ => Set.mem_univ v, fun _ => ⟨v, rfl⟩⟩
    rw [full, hasFDerivWithinAt_univ] at hd
    apply HasFDerivAt.hasFDerivWithinAt
    have rem := (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℂ)).mp hd
    exact (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ)).mpr rem
  exact congrArg (fun g : E →L[ℝ] B => g u) hr.mfderiv

/-- The underlying set of the kernel in the native tangent sequence. -/
def verticalSet (f : X → S) (x : X) : Set E :=
  (TangentSequence.Vertical (E := E) (B := B) f x :
    Set (TangentSpace 𝓘(ℂ, E) x))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℝ V] {f : X → S} {x : X}

/-- The image of the actual complex orthogonal horizontal lift. -/
def horizontalSet (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (ha : x ∈ a.chart.source) (ω : RelativeSymplectic.Form E)
    (nd : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (ty : ∀ u v : E, ω (Complex.I • u) (Complex.I • v) = ω u v) : Set E :=
  Set.range (fun b : B => (nativeComplexHorizontalLift a ha ω nd ty).val b)

/-- Mixed orthogonality characterizes the image of the lift. In the
reverse direction subtract the lift of the projection and use vertical
nondegeneracy on the resulting vertical vector. -/
private theorem horizontal_iff
    (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (ha : x ∈ a.chart.source) (ω : RelativeSymplectic.Form E)
    (nd : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) ω)
    (ty : ∀ u v : E, ω (Complex.I • u) (Complex.I • v) = ω u v) (u : E) :
    u ∈ horizontalSet a ha ω nd ty ↔
      u ∈ mixedOrthogonal (fun b r : E => ω b r)
        (verticalSet (E := E) (B := B) f x) := by
  let p := realProjection (E := E) (B := B) f x
  let T := nativeHorizontalLift a ha ω nd
  change (∃ b : B, T.val b = u) ↔
    ∀ v : E, p v = 0 → mixedValue (fun b r : E => ω b r) u v = 0
  constructor
  · rintro ⟨b, rfl⟩ v hv
    have hvI : p (Complex.I • v) = 0 := by
      have he : p (Complex.I • v) = Complex.I • p v :=
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, B) f x).map_smul Complex.I v
      rw [he, hv, smul_zero]
    have hbase : ω (T.val b) v = 0 :=
      nativeHorizontalLift_orthogonal a ha ω nd b v hv
    have hsecond : ω (T.val b) (Complex.I • v) = 0 :=
      nativeHorizontalLift_orthogonal a ha ω nd b _ hvI
    have hfirst : ω (Complex.I • T.val b) v = 0 := by
      have he : T.val (Complex.I • b) = Complex.I • T.val b :=
        nativeHorizontalLift_map_I a ha ω nd ty b
      rw [← he]
      exact nativeHorizontalLift_orthogonal a ha ω nd (Complex.I • b) v hv
    apply Complex.ext
    · change (ω (T.val b) v +
        ω (Complex.I • T.val b) (Complex.I • v)) / 4 = 0
      rw [ty, hbase, add_zero, zero_div]
    · change (ω (T.val b) (Complex.I • v) -
        ω (Complex.I • T.val b) v) / 4 = 0
      rw [hsecond, hfirst, sub_self, zero_div]
  · intro h
    have horth (v : E) (hv : p v = 0) : ω u v = 0 := by
      have hr := congrArg Complex.re (h v hv)
      change (ω u v + ω (Complex.I • u) (Complex.I • v)) / 4 = 0 at hr
      rw [ty] at hr
      linarith only [hr]
    refine ⟨p u, sub_eq_zero.mp (nd (T.val (p u) - u) ?_ ?_)⟩
    · have hproj : p (T.val (p u)) = p u := T.property (p u)
      change p (T.val (p u) - u) = 0
      rw [map_sub, hproj, sub_self]
    · intro v hv
      have hT : ω (T.val (p u)) v = 0 :=
        nativeHorizontalLift_orthogonal a ha ω nd (p u) v hv
      rw [map_sub]
      change ω (T.val (p u)) v - ω u v = 0
      rw [hT, horth v hv, sub_self]

/-- Transport of the splitting at a point of a relatively Kähler
fibration. Here `E` is the whole tangent model and `Ex` is the vertical
space. The hypotheses on the form are precisely the pointwise type and
vertical nondegeneracy properties used in this argument. The diagonal
identity identifies the complex-linear equivalence with the extension
of the real differential. The last three equalities are onto statements. -/
theorem transportSplitting {m n d e : ℕ}
    (a : TangentSequence.AdaptedChart (E := E) (B := B) f V)
    (ha : x ∈ a.chart.source)
    (_hm : Module.finrank ℂ V = m) (_hn : Module.finrank ℂ B = n)
    (_hdim : d + e = m + n)
    (ω : X → RelativeSymplectic.Form E)
    (nd : VerticallyNondegenerate (realProjection (E := E) (B := B) f x) (ω x))
    (ty : ∀ u v : E, ω x (Complex.I • u) (Complex.I • v) = ω x u v)
    (φ : OpenPartialHomeomorph X (TVec d e))
    (hφ : ∀ y ∈ φ.source,
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, TVec d e) φ y)
    (hψ : ∀ z ∈ φ.target,
      MDifferentiableAt 𝓘(ℂ, TVec d e) 𝓘(ℂ, E) φ.symm z)
    (hx : x ∈ φ.source) :
    let p := φ x
    let F := f ∘ φ.symm
    let D : E →ₗ[ℂ] TVec d e :=
      TangentSequence.projection (E := E) (B := TVec d e) φ x
    let R := realDifferential (E := E) (B := TVec d e) φ x
    let J := realDifferential (E := TVec d e) (B := E) φ.symm p
    let Ω := fun u v : TVec d e => ω (φ.symm p) (J u) (J v)
    let K := verticalSet (E := TVec d e) (B := B) F p
    let L := mixedOrthogonal Ω K
    let Ex := verticalSet (E := E) (B := B) f x
    let Hx := horizontalSet a ha (ω x) nd ty
    ∃ C : SplitComplexification E ≃ₗ[ℂ] SplitComplexification (TVec d e),
      C.toLinearMap = ComplexConnections.projection D ∧
      (∀ u : E, J (R u) = u) ∧
      (∀ v : TVec d e, R (J v) = v) ∧
      (∀ u : E, R (Complex.I • u) = Complex.I • R u) ∧
      (∀ u : E, C (u, toConj u) = (R u, toConj (R u))) ∧
      (∀ b r : E, C ((b, (0 : Conj E)) + ((0 : E), toConj r)) =
        (D b, toConj (D r))) ∧
      (∀ z : SplitComplexification E,
        C (splitConjugation z) = splitConjugation (C z)) ∧
      C '' holAxis Ex = holAxis K ∧
      C '' holAxis Hx = holAxis L ∧
      C '' barAxis Ex = barAxis K := by
  intro p F D R J Ω K L Ex Hx
  let h : φ.MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, TVec d e) :=
    ⟨fun y hy => (hφ y hy).mdifferentiableWithinAt,
      fun z hz => (hψ z hz).mdifferentiableWithinAt⟩
  let A : E ≃ₗ[ℂ] TVec d e := (h.mfderiv hx).toLinearEquiv
  have hR (u : E) : R u = A u := realDifferential_apply (hφ x hx) u
  have hleft (u : E) : J (A u) = u := by
    have germ : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact φ.left_inv hy
    have he := germ.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E))
    rw [mfderiv_comp x (hψ _ (φ.map_source hx)) (hφ x hx), mfderiv_id] at he
    refine (realDifferential_apply (hψ _ (φ.map_source hx)) (A u)).trans ?_
    exact congrArg (fun g : E →L[ℂ] E => g u) he
  have hright (v : TVec d e) : A (J v) = v := by
    obtain ⟨u, rfl⟩ := A.surjective v
    rw [hleft]
  -- Differentiate the germ equality F ∘ φ = f.
  have hK (u : E) : A u ∈ K ↔ u ∈ Ex := by
    have hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, B) f (φ.symm (φ x)) := by
      rw [φ.left_inv hx]
      exact a.projection_differentiable ha
    have hF := hf.comp (φ x) (hψ _ (φ.map_source hx))
    have germ : (f ∘ φ.symm) ∘ φ =ᶠ[𝓝 x] f := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact congrArg f (φ.left_inv hy)
    have he := germ.mfderiv_eq (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, B))
    rw [mfderiv_comp x hF (hφ x hx)] at he
    let P : E →ₗ[ℂ] B := TangentSequence.projection (E := E) (B := B) f x
    let Q : TVec d e →ₗ[ℂ] B :=
      TangentSequence.projection (E := TVec d e) (B := B) F p
    have hPQ : Q (A u) = P u := congrArg (fun g : E →L[ℂ] B => g u) he
    change Q (A u) = 0 ↔ P u = 0
    rw [hPQ]
  -- Evaluate the inverse-chart pullback on the two transported arguments.
  have hpull (u v : E) : Ω (A u) (A v) = ω x u v := by
    change ω (φ.symm (φ x)) (J (A u)) (J (A v)) = ω x u v
    rw [φ.left_inv hx, hleft u, hleft v]
  have hH (u : E) : A u ∈ L ↔ u ∈ Hx :=
    (mixed_transport A Ex K (fun b r => ω x b r) Ω hK hpull u).trans
      (horizontal_iff a ha (ω x) nd ty u).symm
  have hVimages := axis_images A Ex K hK
  have hHimages := axis_images A Hx L hH
  refine ⟨splitEquiv A, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hVimages.1, hHimages.1, hVimages.2⟩
  · apply LinearMap.ext
    intro z
    rfl
  · intro u
    exact (congrArg (fun w => J w) (hR u)).trans (hleft u)
  · intro v
    exact (hR (J v)).trans (hright v)
  · intro u
    rw [hR (Complex.I • u), hR u, map_smul]
  · intro u
    exact congrArg (fun w : TVec d e => (w, toConj w)) (hR u).symm
  · intro b r
    have hs : (b, (0 : Conj E)) + ((0 : E), toConj r) = (b, toConj r) :=
      Prod.ext (add_zero b) (zero_add (toConj r))
    exact congrArg (fun z => splitEquiv A z) hs
  · intro z
    rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.SplitChartDifferential

end