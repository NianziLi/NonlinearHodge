import ComplexFiberBundle.Geometry.ChernConnections.ChernDolbeaultOverlap

/-! # Chern overlaps from compatible families of fiber automorphisms -/

noncomputable section

open Complex Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.ChernConnection

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The push-forward of a vector field by a fiber automorphism, evaluated
by differentiating at the inverse image of the target point. -/
def fiberPushforward (g : V ≃ V) : (V → V) →ₗ[ℂ] (V → V) where
  toFun u z := fderiv ℂ g (g.symm z) (u (g.symm z))
  map_add' u v := by
    funext z
    exact map_add _ _ _
  map_smul' c u := by
    funext z
    exact map_smul _ _ _

@[simp] theorem fiberPushforward_apply_image (g : V ≃ V) (u : V → V) (z : V) :
    fiberPushforward g u (g z) = fderiv ℂ g z (u z) := by
  simp [fiberPushforward]

section RealDerivative

variable [NormedSpace ℝ V]

/-- Right logarithmic derivative of the family, using real base tangent
vectors and the fixed inverse fiber map at the center. -/
def fiberRightLogDerivative (g : B → V ≃ V) (s : B) : B →ₗ[ℝ] (V → V) where
  toFun b z := fderiv ℝ (fun t => g t ((g s).symm z)) s b
  map_add' b c := by
    funext z
    exact map_add _ _ _
  map_smul' r b := by
    funext z
    exact map_smul _ _ _

omit [NormedSpace ℂ V] in
@[simp] theorem fiberRightLogDerivative_apply_image (g : B → V ≃ V) (s b : B) (z : V) :
    fiberRightLogDerivative g s b (g s z) = fderiv ℝ (fun t => g t z) s b := by
  simp [fiberRightLogDerivative]

omit [NormedSpace ℂ V] in
/-- The Fréchet derivative formula agrees with the derivative along the
curve appearing in Definition 4.11. -/
theorem fiberRightLogDerivative_hasDerivAt (g : B → V ≃ V) (s b : B) (z : V)
    {γ : ℝ → B} (hγ : HasDerivAt γ b 0) (start : γ 0 = s)
    (smooth : DifferentiableAt ℝ (fun t => g t ((g s).symm z)) s) :
    HasDerivAt (fun t => g (γ t) ((g s).symm z)) (fiberRightLogDerivative g s b z) 0 := by
  have hs : HasFDerivAt (fun t => g t ((g s).symm z))
      (fderiv ℝ (fun t => g t ((g s).symm z)) s) (γ 0) := by
    rw [start]
    exact smooth.hasFDerivAt
  exact hs.comp_hasDerivAt 0 hγ

end RealDerivative

section Charts

variable {X S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {K : Submodule ℝ (V → V)} {f : X → S}

/-- The transition on the overlap is given by a family of fiber maps in
the source base coordinates. At the selected base point the fiber map
is holomorphic and the two compatibility tests are those of Definition
4.11, expressed using the actual derivatives. -/
structure CompatibleFiberChange (K : Submodule ℝ (V → V))
    (A C : RealProductChart f E B V) (x : X) where
  automorphism : B → V ≃ V
  onOverlap : ∀ y ∈ A.chart.source, y ∈ C.chart.source →
    automorphism (C.chart y).1 (C.chart y).2 = (A.chart y).2
  holomorphic : Differentiable ℂ (automorphism (C.chart x).1 : V → V)
  preserves : ∀ u : K, fiberPushforward (automorphism (C.chart x).1) u.val ∈ K
  logarithmic_mem : ∀ b, fiberRightLogDerivative automorphism (C.chart x).1 b ∈ K

variable {A C : RealProductChart f E B V} {x : X}

/-- Derive all derivative data of the overlap from the actual smooth
charts and the compatible fiber automorphisms. -/
def CompatibleFiberChange.toTransition (T : CompatibleFiberChange K A C x)
    (hx : x ∈ C.chart.source)
    (invSmooth : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞ C.chart.symm C.chart.target) :
    UnitaryFiberTransition (K := K) A C x where
  fiberChange p := T.automorphism p.1 p.2
  push := fiberPushforward (T.automorphism (C.chart x).1)
  preserves := T.preserves
  logarithmic := (fiberRightLogDerivative T.automorphism (C.chart x).1).codRestrict K
    T.logarithmic_mem
  onFiber y hyA hyC hxy := by
    let F : B × V → V := fun p => T.automorphism p.1 p.2
    have base : (C.chart y).1 = (C.chart x).1 := by
      rw [C.adapted y hyC, C.adapted x hx, hxy]
    have coordinate : F ∘ C.chart =ᶠ[𝓝 y] Prod.snd ∘ A.chart := by
      filter_upwards [A.chart.open_source.mem_nhds hyA, C.chart.open_source.mem_nhds hyC] with z hzA hzC
      exact T.onOverlap z hzA hzC
    have agree : F =ᶠ[𝓝 (C.chart y)] A.fiberChange C := by
      have htarget := C.chart.open_target.mem_nhds (C.chart.map_source hyC)
      have hwithin : ContinuousAt C.chart.symm (C.chart y) :=
        (C.chart.continuousOn_symm.continuousAt htarget)
      have hin : C.chart.symm (C.chart y) ∈ A.chart.source := by
        rw [C.chart.left_inv hyC]
        exact hyA
      filter_upwards [htarget, hwithin (A.chart.open_source.mem_nhds hin)] with p hpt hpA
      have e := T.onOverlap (C.chart.symm p) hpA (C.chart.map_target hpt)
      rw [C.chart.right_inv hpt] at e
      exact e
    have hinv := (invSmooth.contMDiffAt
      (C.chart.open_target.mem_nhds (C.chart.map_source hyC))).mdifferentiableAt (by simp)
    refine ⟨coordinate,
      agree.differentiableAt_iff.mpr (A.fiberChange_differentiableAt C hyA hyC hinv), ?_, ?_, ?_⟩
    · change DifferentiableAt ℂ (T.automorphism (C.chart y).1 : V → V) (C.chart y).2
      rw [base]
      exact T.holomorphic _
    · intro u
      change fiberPushforward (T.automorphism (C.chart x).1) u
        (T.automorphism (C.chart y).1 (C.chart y).2) =
        fderiv ℂ (T.automorphism (C.chart y).1 : V → V) (C.chart y).2 (u (C.chart y).2)
      rw [base, fiberPushforward_apply_image]
    · intro b
      change fiberRightLogDerivative T.automorphism (C.chart x).1 b
        (T.automorphism (C.chart y).1 (C.chart y).2) =
        fderiv ℝ (fun s => T.automorphism s (C.chart y).2) (C.chart y).1 b
      rw [base, fiberRightLogDerivative_apply_image]

section Atlas

open ComplexConnections

variable {ι κ : Type*} [FiniteDimensional ℂ V]
  (direct : ∀ b : K, I • b.val ∈ K → b = 0)

/-- A smooth collection of unitary product frames with a common quotient
operator and compatible transitions gives the tangent atlas used in
the Chern construction. -/
def TangentUnitaryAtlas.of_compatible_families
    (charts : ι → RealProductChart f E B V)
    (chart_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,B × V) ∞ (charts i).chart (charts i).chart.source)
    (chart_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,E) ∞
      (charts i).chart.symm (charts i).chart.target)
    (base_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (charts i).base (charts i).base.source)
    (base_inverse_smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞
      (charts i).base.symm (charts i).base.target)
    (covers : ∀ x, ∃ i, x ∈ (charts i).chart.source)
    (coeff : ι → OperatorCoefficients B K)
    (hf : MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,B) f)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (graph : X → Set (E × E))
    (rep : ∀ i (x : (charts i).chart.source),
      (charts i).dolbeaultGraph (coeff i) x = graph x.val)
    (changes : ∀ i j x, x ∈ (charts i).chart.source → x ∈ (charts j).chart.source →
      Nonempty (CompatibleFiberChange K (charts i) (charts j) x)) :
    TangentUnitaryAtlas (E := E) (B := B) direct ι f :=
  TangentUnitaryAtlas.of_global_dolbeault_graph direct charts chart_smooth chart_inverse_smooth
    base_smooth base_inverse_smooth covers coeff hf hol graph rep
    (fun i j x hi hj => ⟨(changes i j x hi hj).some.toTransition hj (chart_inverse_smooth j)⟩)

/-- If the cross changes between two atlases are compatible in the sense
of Definition 4.11, the resulting Chern lift is independent of the atlas. -/
theorem TangentUnitaryAtlas.horizontal_eq_of_compatible_families
    (A₁ : TangentUnitaryAtlas (E := E) (B := B) direct ι f)
    (A₂ : TangentUnitaryAtlas (E := E) (B := B) direct κ f)
    (graph : X → Set (E × E))
    (rep₁ : ∀ i (x : (A₁.charts i).chart.source),
      (A₁.charts i).dolbeaultGraph (A₁.coeff i) x = graph x.val)
    (rep₂ : ∀ j (x : (A₂.charts j).chart.source),
      (A₂.charts j).dolbeaultGraph (A₂.coeff j) x = graph x.val)
    (hol : ∀ a : K, Differentiable ℂ a.val)
    (changes : ∀ i j x, x ∈ (A₁.charts i).chart.source → x ∈ (A₂.charts j).chart.source →
      Nonempty (CompatibleFiberChange K (A₁.charts i) (A₂.charts j) x)) :
    A₁.horizontal direct = A₂.horizontal direct :=
  TangentUnitaryAtlas.horizontal_eq_of_shared_graph direct A₁ A₂ graph rep₁ rep₂ hol
    (fun i j x hi hj => ⟨(changes i j x hi hj).some.toTransition hj (A₂.chart_inverse_smooth j)⟩)

end Atlas

end Charts

end NonlinearHodge.PaperGeometry.ChernConnection
