import NonlinearBKNMorphism.Geometry.Graphs.Correspondence
import NonlinearBKNMorphism.Algebra.Hermitian.Normal

/-!
# The normal coefficients of the graph of a morphism

Li–Sheng, §§6.3–6.4. The tangent space on the source is spanned over
the reals by a complex frame and its rotation. The frame need not vary
smoothly for the vanishing tests. In the applications the identification
of the real vertical pair with the Hermitian space is chosen isometric,
and the frame is chosen unitary.

For the graph the (0,1) entry q is the antilinear differential of the
second component and the first entry is zero in this pair. The entry t is
the product Higgs field evaluated on the projected tangent. The two
remaining entries are determined by the (1,0) and (0,1) parts of Du,
which are p − t and q − b respectively. Thus a horizontal lift for D
suffices for the reconstruction.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

/-- A choice of complex frame and a realization of the vertical pair.
`image` identifies the relative tangent subspace before any differential
operator is tested. -/
structure GraphChart (F : SmoothMorphism P Q) (I : TotalJ P) (E : X → Type*) (n : ℕ)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)] where
  frame : (x : X) → Fin n → RealT B V x
  spans : ∀ x, Submodule.span ℝ (Set.range (frame x) ∪ Set.range (I.J x ∘ frame x)) = ⊤
  identify : (x : X) → (verticalSpace B V P.f x × verticalSpace B W Q.f (F.map x)) ≃ₗ[ℝ] E x
  complex : ∀ x v w, identify x (P.J x v, Q.J (F.map x) w) =
    Complex.I • identify x (v,w)
  tangent : (x : X) → Submodule ℂ (E x)
  image : ∀ x y, identify x y ∈ tangent x ↔ y ∈ (F.dv x).graph

namespace GraphChart

private theorem split_mem {A : Type*} [AddCommGroup A] [Module ℂ A] (L : Submodule ℂ A)
    (u v : A) :
    ((2 : ℂ)⁻¹ • (u - Complex.I • v) ∈ L ∧
      (2 : ℂ)⁻¹ • (u + Complex.I • v) ∈ L) ↔ u ∈ L ∧ v ∈ L := by
  rw [L.smul_mem_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0),
    L.smul_mem_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
  constructor
  · rintro ⟨hm,hp⟩
    have ha := L.add_mem hp hm
    have hb := L.sub_mem hp hm
    rw [show u + Complex.I • v + (u - Complex.I • v) = (2 : ℂ) • u by
      rw [two_smul]; abel, L.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)] at ha
    rw [show u + Complex.I • v - (u - Complex.I • v) = (2 : ℂ) • Complex.I • v by
      rw [two_smul]; abel, L.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0),
      L.smul_mem_iff Complex.I_ne_zero] at hb
    exact ⟨ha,hb⟩
  · rintro ⟨hu,hv⟩
    exact ⟨L.sub_mem hu (L.smul_mem _ hv), L.add_mem hu (L.smul_mem _ hv)⟩

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

/-- Extract the four components from the actual manifold differential of
the morphism and the specified tensors. -/
def coeff (x : X) (i : Fin n) : Components (E x) :=
  let a := C.frame x i
  let r := bundleD (B := B) (V := V) P.f x a
  let u := C.identify x (F.graphDu H G x a)
  let v := C.identify x (F.graphDu H G x (I.J x a))
  let q := C.identify x (0, F.dbar I K x a)
  let t := C.identify x (θ.theta x r, η.theta (F.map x) r)
  ⟨(2 : ℂ)⁻¹ • (u - Complex.I • v) + t, q, t, q - (2 : ℂ)⁻¹ • (u + Complex.I • v)⟩

/-- The D'' differential is q minus t. -/
theorem doublePrime_eq (x : X) (i : Fin n) :
    (C.coeff K θ η H G x i).q - (C.coeff K θ η H G x i).t =
      C.identify x (F.graphDbarTheta I K θ η x (C.frame x i)) := by
  rw [SmoothMorphism.graphDbarTheta, map_sub]
  rfl

/-- The real D differential is recovered by evaluating the sum of its
(1,0) and (0,1) parts on the chosen tangent. -/
theorem total_eq (x : X) (i : Fin n) :
    ((C.coeff K θ η H G x i).p - (C.coeff K θ η H G x i).t) +
      ((C.coeff K θ η H G x i).q - (C.coeff K θ η H G x i).b) =
      C.identify x (F.graphDu H G x (C.frame x i)) := by
  simp only [coeff, add_sub_cancel_right, sub_sub_cancel]
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem test_frame (x : X) {A : Type*} [AddCommGroup A] [Module ℝ A]
    (f : RealT B V x →ₗ[ℝ] A) (hf : ∀ i, f (C.frame x i) = 0)
    (hj : ∀ i, f (I.J x (C.frame x i)) = 0) (a : RealT B V x) : f a = 0 := by
  have h : ⊤ ≤ LinearMap.ker f := by
    rw [← C.spans x]
    apply Submodule.span_le.mpr
    rintro y (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hf i
    · exact hj i
  exact h (Submodule.mem_top : a ∈ (⊤ : Submodule ℝ (RealT B V x)))

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

theorem normal_flat (x : X) (i : Fin n) :
    ((C.coeff K θ η H G x i).normal (C.tangent x)).IsFlat ↔
      F.graphDu H G x (C.frame x i) ∈ (F.dv x).graph ∧
      F.graphDu H G x (I.J x (C.frame x i)) ∈ (F.dv x).graph := by
  rw [Components.normal_flat_iff]
  simp only [coeff, add_sub_cancel_right, sub_sub_cancel, split_mem, C.image]

theorem normal_higgs (x : X) (i : Fin n) :
    ((C.coeff K θ η H G x i).normal (C.tangent x)).IsHiggs ↔
      F.dbar I K x (C.frame x i) = 0 ∧
      F.thetaNormal θ η x (bundleD (B := B) (V := V) P.f x (C.frame x i)) = 0 := by
  rw [Components.normal_higgs_iff]
  simp only [coeff, C.image, LinearMap.mem_graph_iff, map_zero, SmoothMorphism.thetaNormal,
    normalProjection_apply, sub_eq_zero]

/-- The normal flatness criterion evaluated on a complex frame. -/
theorem flat_iff (hf : F.FiberwiseHolomorphic) :
    F.IsFlat H G ↔ ∀ x i, ((C.coeff K θ η H G x i).normal (C.tangent x)).IsFlat := by
  constructor
  · intro h x i
    have hall := ((F.flat_iff_graph H G).mp ⟨hf,h⟩).2 x
    exact (C.normal_flat K θ η H G x i).mpr ⟨hall _,hall _⟩
  · intro h
    refine ((F.flat_iff_graph H G).mpr ⟨F.graph_subfibration_iff.mpr hf, ?_⟩).2
    intro x a
    let π := bundleD (B := B) (V := V) P.f x
    let l := ((F.d x).comp (H.lift x) - G.lift (F.map x)).comp π
    have he (w : RealT B V x) : F.graphDu H G x w ∈ (F.dv x).graph ↔ l w = 0 := by
      rw [F.graphDu_normal]
      simp only [l,π,LinearMap.comp_apply,LinearMap.sub_apply,sub_eq_zero]
    have hs (i : Fin n) := (C.normal_flat K θ η H G x i).mp (h x i)
    exact (he a).mpr (C.test_frame x l (fun i => (he _).mp (hs i).1)
      (fun i => (he _).mp (hs i).2) a)

/-- The normal Higgs criterion evaluated on a complex frame. -/
theorem higgs_iff (hf : F.FiberwiseHolomorphic) :
    F.IsHiggs I K θ η ↔ ∀ x i, ((C.coeff K θ η H G x i).normal (C.tangent x)).IsHiggs := by
  constructor
  · intro h x i
    have hg := (F.higgs_iff_graph I K θ η H).mp h
    exact (C.normal_higgs K θ η H G x i).mpr (F.graphHiggs_split I K θ η hg x _)
  · intro h
    refine (F.higgs_iff_graph I K θ η H).mpr ⟨F.graph_subfibration_iff.mpr hf, ?_⟩
    intro x a
    have hs (i : Fin n) := (C.normal_higgs K θ η H G x i).mp (h x i)
    let l := (2 : ℝ)⁻¹ • (F.d x + (K.J (F.map x)).comp ((F.d x).comp (I.J x)))
    have hd (w : RealT B V x) : F.dbar I K x w = 0 ↔ l w = 0 :=
      Subtype.ext_iff
    have hdj (i : Fin n) : l (I.J x (C.frame x i)) = 0 := by
      rw [← hd, F.dbar_antilinear, (hs i).1, map_zero, neg_zero]
    let π := bundleD (B := B) (V := V) P.f x
    let m := (η.theta (F.map x) - (F.dv x).comp (θ.theta x)).comp π
    have ht (w : RealT B V x) : m w = F.thetaNormal θ η x (π w) := rfl
    have htj (i : Fin n) : m (I.J x (C.frame x i)) = 0 := by
      rw [ht, show π (I.J x (C.frame x i)) = _ from I.base _ _,
        F.thetaNormal_linear θ η hf, (hs i).2, map_zero]
    have hda := (hd a).mpr (C.test_frame x l (fun i => (hd _).mp (hs i).1) hdj a)
    have hta := C.test_frame x m (fun i => (hs i).2) htj a
    rw [F.graphDbarTheta_normal, hda]
    exact hta.symm

end GraphChart

end

end NonlinearBKNMorphism.Graphs
