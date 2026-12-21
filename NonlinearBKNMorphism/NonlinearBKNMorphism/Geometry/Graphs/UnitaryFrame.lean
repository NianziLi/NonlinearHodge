import NonlinearBKNMorphism.Geometry.Graphs.Unitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module

/-!
# Unitary models for the graph construction

Li–Sheng, §6.4, with the direct sum metric in §6.2. Given the three
Hermitian metrics and a fiberwise holomorphic smooth morphism, the
complex frames and the normal projection used for scalar energies
can be constructed pointwise. No global triviality is needed.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Graphs

namespace Hermitian

variable {T : Type*} [AddCommGroup T] [Module ℝ T] {J : T →ₗ[ℝ] T}

/-- Use the given endomorphism for multiplication by i. This instance is
only used inside the proof of existence of the orthonormal coordinates. -/
@[instance_reducible] private def complexModule (sq : ∀ v, J (J v) = -v) : Module ℂ T where
  smul c v := c.re • v + c.im • J v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul c d v := by
    change (c*d).re • v + (c*d).im • J v =
      c.re • (d.re • v + d.im • J v) + c.im • J (d.re • v + d.im • J v)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, sq]
    module
  smul_zero c := by
    change c.re • (0 : T) + c.im • J 0 = 0
    simp
  smul_add c a b := by
    change c.re • (a + b) + c.im • J (a + b) =
      (c.re • a + c.im • J a) + (c.re • b + c.im • J b)
    rw [map_add, smul_add, smul_add]
    abel
  add_smul c d v := by
    change (c+d).re • v + (c+d).im • J v =
      (c.re • v + c.im • J v) + (d.re • v + d.im • J v)
    rw [Complex.add_re, Complex.add_im, add_smul, add_smul]
    abel
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp

/-- A unitary identification with the complex Euclidean model of the
correct dimension. The real scalar action is the original one. -/
structure Model (g : Hermitian T J) (n : ℕ) where
  toEuclidean : T ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n)
  complex : ∀ a, toEuclidean (J a) = Complex.I • toEuclidean a
  isometric : ∀ a b, inner ℂ (toEuclidean a) (toEuclidean b) = g.form a b
  frame : Fin n → T
  unitary : ∀ i j, g.form (frame i) (frame j) = if i = j then 1 else 0
  spans : Submodule.span ℝ (Set.range frame ∪ Set.range (J ∘ frame)) = ⊤


private theorem adapted_basis {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] (U : Submodule ℂ A) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ A)) ℂ A, ∀ i,
      b i ∈ U ∨ b i ∈ Uᗮ := by
  let L : Bool → Submodule ℂ A := fun k => if k then U else Uᗮ
  have ho : OrthogonalFamily ℂ (fun k => L k) (fun k => (L k).subtypeₗᵢ) := by
    apply orthogonalFamily_iff_pairwise.mpr
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact (show Uᗮ ≤ Uᗮ from le_rfl)
    · exact (show U ≤ Uᗮᗮ from U.le_orthogonal_orthogonal)
    · exact (hij rfl).elim
  have htop : iSup L = ⊤ := by
    apply top_unique
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
    exact sup_le (le_iSup L true) (le_iSup L false)
  have hL : DirectSum.IsInternal L :=
    ho.isInternal_iff.mpr (by rw [htop, Submodule.top_orthogonal_eq_bot])
  refine ⟨hL.subordinateOrthonormalBasis rfl ho, fun i => ?_⟩
  have h := hL.subordinateOrthonormalBasis_subordinate rfl i ho
  unfold L at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Each frame vector lies in the specified complex subspace or its
metric orthogonal complement. -/
def Model.Adapted {g : Hermitian T J} {n : ℕ} (m : Model g n) (L : Submodule ℝ T) : Prop :=
  ∀ i, m.frame i ∈ L ∨ ∀ v ∈ L, g.form v (m.frame i) = 0

theorem exists_adapted_model [FiniteDimensional ℝ T] (g : Hermitian T J)
    (sq : ∀ a, J (J a) = -a) :
    ∀ L : Submodule ℝ T, (∀ a ∈ L, J a ∈ L) →
      ∃ m : Model g (Module.finrank ℝ T / 2), m.Adapted L := by
  intro L hj
  let _ : Module ℂ T := complexModule sq
  have he (z : ℂ) (v : T) : z • v = z.re • v + z.im • J v := rfl
  let _ : IsScalarTower ℝ ℂ T := IsScalarTower.of_algebraMap_smul fun r v => by
    change (r : ℂ) • v = r • v
    rw [he, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  let _ : FiniteDimensional ℂ T := Module.Finite.of_restrictScalars_finite ℝ ℂ T
  have dim : Module.finrank ℝ T / 2 = Module.finrank ℂ T := by
    rw [← Module.finrank_mul_finrank ℝ ℂ T, Complex.finrank_real_complex]
    omega
  have hm (x y : T) (z : ℂ) : g.form x (z • y) = z * g.form x y := by
    rw [he, map_add, map_smul, map_smul, g.linear_I, Complex.real_smul,
      Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]
  let core : InnerProductSpace.Core ℂ T :=
    { inner := fun x y => g.form x y
      conj_inner_symm := fun x y => (g.symm x y).symm
      re_inner_nonneg := by
        intro x
        change 0 ≤ (g.form x x).re
        by_cases h : x = 0
        · simp [h]
        · exact (g.pos x h).le
      add_left := by
        intro x y z
        exact LinearMap.congr_fun (map_add g.form x y) z
      smul_left := by
        intro x y z
        change g.form (z • x) y = star z * g.form x y
        rw [g.symm, hm, star_mul, mul_comm, ← g.symm]
      definite := by
        intro x hx
        by_contra h
        have hp := g.pos x h
        rw [show g.form x x = 0 from hx, Complex.zero_re] at hp
        exact lt_irrefl _ hp }
  let _ : NormedAddCommGroup T := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ T := InnerProductSpace.ofCore core.toCore
  let L' : Submodule ℂ T :=
    { carrier := L
      zero_mem' := L.zero_mem
      add_mem' := L.add_mem
      smul_mem' := by
        intro z x hx
        change z • x ∈ L
        rw [he]
        exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ (hj x hx)) }
  obtain ⟨b,hb⟩ := adapted_basis L'
  rw [dim]
  refine ⟨⟨b.repr.toLinearEquiv.restrictScalars ℝ, ?_, ?_, b, b.inner_eq_ite, ?_⟩, ?_⟩
  · intro a
    change b.repr (J a) = Complex.I • b.repr a
    rw [← map_smul, he, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
  · intro a c
    exact b.repr.inner_map_map a c
  · refine top_unique ?_
    intro v _
    let S := Submodule.span ℝ (Set.range b ∪ Set.range (J ∘ b))
    rw [← b.sum_repr v]
    apply S.sum_mem
    intro i _
    rw [he]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (Or.inl ⟨i,rfl⟩)))
      (S.smul_mem _ (Submodule.subset_span (Or.inr ⟨i,rfl⟩)))

  · intro i
    rcases hb i with h|h
    · exact Or.inl h
    · exact Or.inr ((L'.mem_orthogonal _).mp h)

theorem model_nonempty [FiniteDimensional ℝ T] (g : Hermitian T J)
    (sq : ∀ a, J (J a) = -a) :
    Nonempty (Model g (Module.finrank ℝ T / 2)) := by
  obtain ⟨m,_⟩ := g.exists_adapted_model sq ⊥ (by simp)
  exact ⟨m⟩

variable {D : Type*} [AddCommGroup D] [Module ℝ D] {K : D →ₗ[ℝ] D}
  {g : Hermitian T J} {h : Hermitian D K} {n m : ℕ}

/-- The vertical derivative in the two Hermitian coordinate systems. -/
def Model.conjugate (a : Model g n) (b : Model h m) (f : T →ₗ[ℝ] D)
    (hf : ∀ v, f (J v) = K (f v)) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun z := b.toEuclidean (f (a.toEuclidean.symm z))
  map_add' := by intros; simp only [map_add]
  map_smul' := by
    intro c v
    have j : a.toEuclidean.symm (Complex.I • v) = J (a.toEuclidean.symm v) := by
      apply a.toEuclidean.injective
      rw [a.complex, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have split {Y : Type} [AddCommGroup Y] [Module ℂ Y] (w : Y) :
        c • w = c.re • w + c.im • (Complex.I • w) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul,
        Complex.re_add_im]
    change _ = c • b.toEuclidean (f (a.toEuclidean.symm v))
    rw [split v, split (b.toEuclidean _), map_add, map_smul, map_smul, j,
      map_add, map_smul, map_smul, hf, map_add, map_smul, map_smul, b.complex]

@[simp] theorem Model.conjugate_apply (a : Model g n) (b : Model h m)
    (f : T →ₗ[ℝ] D) (hf : ∀ v, f (J v) = K (f v)) (v : T) :
    a.conjugate b f hf (a.toEuclidean v) = b.toEuclidean (f v) := by
  change b.toEuclidean (f (a.toEuclidean.symm (a.toEuclidean v))) = _
  rw [LinearEquiv.symm_apply_apply]

end Hermitian

section OrthogonalProjection

variable {A D : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [FiniteDimensional ℂ A] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [FiniteDimensional ℂ D]

/-- Orthogonal projection to the normal of the graph realizes its quotient
representative with the metric correction (1 + A A*)⁻¹. -/
theorem orthogonal_graph (L : A →ₗ[ℂ] D) (v : WithLp 2 (A × D)) :
    let e := WithLp.linearEquiv 2 ℂ (A × D)
    let T := L.graph.comap e.toLinearMap
    e (Tᗮ.starProjection v) = normalRepresentative L (normalProjection L (e v)) := by
  intro e T
  apply normalRepresentative_unique
  · have ht : T.starProjection v ∈ T :=
      (T.orthogonalProjectionOnto v).property
    have hz : normalProjection L (e (T.starProjection v)) = 0 := by
      rw [← LinearMap.mem_ker, ker_normalProjection]
      exact ht
    rw [Submodule.starProjection_orthogonal_val, map_sub, map_sub, hz, sub_zero]
  · intro q hq
    have ht : e.symm q ∈ T := by
      change e (e.symm q) ∈ L.graph
      rwa [LinearEquiv.apply_symm_apply]
    have ho : Tᗮ.starProjection v ∈ Tᗮ :=
      (Tᗮ.orthogonalProjectionOnto v).property
    have hz := (T.mem_orthogonal _).mp ho _ ht
    have hz' : inner ℂ (Tᗮ.starProjection v) (e.symm q) = 0 := by
      rw [← inner_conj_symm, hz, map_zero]
    rw [WithLp.prod_inner_apply] at hz'
    exact hz'

end OrthogonalProjection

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

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) {I : TotalJ P} (g : GraphMetric P Q I)
  (hf : F.FiberwiseHolomorphic)


/-- The complex dimension of the source tangent space. -/
abbrev sourceDim (B V : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Module.finrank ℝ (B × V) / 2

private theorem sourceExists (x : X) :
    ∃ m : Hermitian.Model (g.source x) (sourceDim B V),
      m.Adapted (verticalSpace B V P.f x) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ (RealT B V x) := inferInstanceAs (FiniteDimensional ℝ (B × V))
  apply (g.source x).exists_adapted_model (I.square x)
  intro a ha
  change bundleD (B := B) (V := V) P.f x (I.J x a) = 0
  rw [I.base, show bundleD (B := B) (V := V) P.f x a = 0 from ha, smul_zero]

/-- The unitary frame is adapted to the source vertical subspace. -/
def sourceModel (x : X) : Hermitian.Model (g.source x) (sourceDim B V) :=
  Classical.choose (sourceExists g x)

abbrev firstDim (P : ComplexFiberBundleOver B V X S Y) (x : X) :=
  Module.finrank ℝ (verticalSpace B V P.f x) / 2

def firstModel (x : X) : Hermitian.Model (g.first x) (firstDim P x) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ (RealT B V x) := inferInstanceAs (FiniteDimensional ℝ (B × V))
  exact Classical.choice ((g.first x).model_nonempty (P.square x))

def secondModel (z : Z) : Hermitian.Model (g.second z) (firstDim Q z) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ (RealT B W z) := inferInstanceAs (FiniteDimensional ℝ (B × W))
  exact Classical.choice ((g.second z).model_nonempty (Q.square z))

/-- The vertical pair with the direct sum Hilbert norm. -/
abbrev HilbertPair (x : X) :=
  WithLp 2 (EuclideanSpace ℂ (Fin (firstDim P x)) ×
    EuclideanSpace ℂ (Fin (firstDim Q (F.map x))))

/-- The graph of the coordinate differential in the Hilbert direct sum. -/
def tangentModel (x : X) : Submodule ℂ (F.HilbertPair x) :=
  ((firstModel g x).conjugate (secondModel g (F.map x)) (F.dv x) (hf x)).graph.comap
    (WithLp.linearEquiv 2 ℂ _).toLinearMap

/-- Every fiberwise holomorphic smooth morphism carries a pointwise graph
chart in the given Hermitian metrics. -/
def unitaryChart : GraphChart F I F.HilbertPair (sourceDim B V) where
  frame x := (sourceModel g x).frame
  spans x := (sourceModel g x).spans
  identify x := ((firstModel g x).toEuclidean.prodCongr
    (secondModel g (F.map x)).toEuclidean).trans (WithLp.linearEquiv 2 ℝ _).symm
  complex x v w := by
    apply (WithLp.linearEquiv 2 ℂ _).injective
    exact Prod.ext ((firstModel g x).complex v) ((secondModel g (F.map x)).complex w)
  tangent := F.tangentModel g hf
  image x y := by
    rw [tangentModel, Submodule.mem_comap, LinearMap.mem_graph_iff, LinearMap.mem_graph_iff]
    let a := firstModel g x
    let b := secondModel g (F.map x)
    change b.toEuclidean y.2 =
      a.conjugate b (F.dv x) (hf x) (a.toEuclidean y.1) ↔ _
    rw [Hermitian.Model.conjugate_apply, b.toEuclidean.injective.eq_iff]

theorem unitaryChart_isUnitaryFor : (F.unitaryChart g hf).IsUnitaryFor g where
  orthonormal x := (sourceModel g x).unitary
  isometric x a b := by
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) ((firstModel g x).isometric a.1 b.1)
      ((secondModel g (F.map x)).isometric a.2 b.2)

theorem unitaryChart_projection (x : X) :
    ((F.unitaryChart g hf).tangent x).HasOrthogonalProjection := inferInstance


theorem unitaryChart_adapted (x : X) (i : Fin (sourceDim B V)) :
    (F.unitaryChart g hf).frame x i ∈ verticalSpace B V P.f x ∨
    ∀ v ∈ verticalSpace B V P.f x, (g.source x).form v ((F.unitaryChart g hf).frame x i) = 0 :=
  Classical.choose_spec (sourceExists g x) i

theorem sourceDim_eq (B V : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    sourceDim B V = Module.finrank ℂ B + Module.finrank ℝ V / 2 := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  rw [sourceDim, Module.finrank_prod, ← Module.finrank_mul_finrank ℝ ℂ B,
    Complex.finrank_real_complex]
  omega

/-- The real rank of the relative tangent is the rank of the typical
fiber whenever a horizontal splitting is given. -/
theorem vertical_rank (H : Horizontal P) (x : X) :
    Module.finrank ℝ (verticalSpace B V P.f x) = Module.finrank ℝ V := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ (RealT B V x) := inferInstanceAs (FiniteDimensional ℝ (B × V))
  let p := bundleD (B := B) (V := V) P.f x
  have h : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.mpr (fun b => ⟨H.lift x b, H.base x b⟩)
  have e := p.finrank_range_add_finrank_ker
  rw [h, finrank_top] at e
  change Module.finrank ℝ B + Module.finrank ℝ p.ker = Module.finrank ℝ (B × V) at e
  rw [Module.finrank_prod] at e
  exact Nat.add_left_cancel e

/-- The first graph criterion now uses only the metrics and the morphism
to build the unitary frames, Hilbert spaces and orthogonal projections. -/
theorem unitary_flat_iff (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q) :
    F.IsFlat H G ↔ ∀ x i,
      (((F.unitaryChart g hf).coeff K θ η H G x i).normal
        ((F.unitaryChart g hf).tangent x)).IsFlat :=
  (F.unitaryChart g hf).flat_iff K θ η H G hf

theorem unitary_higgs_iff (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q) :
    F.IsHiggs I K θ η ↔ ∀ x i,
      (((F.unitaryChart g hf).coeff K θ η H G x i).normal
        ((F.unitaryChart g hf).tangent x)).IsHiggs :=
  (F.unitaryChart g hf).higgs_iff K θ η H G hf


/-- Actual vertical error in the horizontal-lift equation. -/
def liftError (H : Horizontal P) (G : Horizontal Q) (x : X) (b : B) :
    verticalSpace B W Q.f (F.map x) :=
  ⟨F.d x (H.lift x b) - G.lift (F.map x) b, by
    rw [LinearMap.mem_ker, map_sub, F.d_over, H.base, G.base, sub_self]⟩

/-- The normal derivative on the graph is the horizontal-lift error
evaluated on the projection of the tangent. -/
theorem graphDu_quotient (H : Horizontal P) (G : Horizontal Q) (x : X) (a : RealT B V x) :
    normalProjection (F.dv x) (F.graphDu H G x a) =
      F.liftError H G x (bundleD (B := B) (V := V) P.f x a) := by
  apply Subtype.ext
  rw [normalProjection_apply, Submodule.coe_sub, F.dv_val]
  simp only [graphDu, liftError, map_sub]
  abel

/-- The orthogonal representative of the graph derivative in the two
unitary coordinate systems. -/
theorem normalVelocity_formula (H : Horizontal P) (G : Horizontal Q)
    (x : X) (a : RealT B V x) :
    let p := firstModel g x
    let q := secondModel g (F.map x)
    let L := p.conjugate q (F.dv x) (hf x)
    let b := bundleD (B := B) (V := V) P.f x a
    WithLp.ofLp ((F.unitaryChart g hf).normalVelocity H G x a) =
      normalRepresentative L (q.toEuclidean (F.liftError H G x b)) := by
  intro p q L b
  refine (orthogonal_graph L ((F.unitaryChart g hf).identify x
    (F.graphDu H G x a))).trans ?_
  apply congrArg (normalRepresentative L)
  let w := F.graphDu H G x a
  change q.toEuclidean w.2 - p.conjugate q (F.dv x) (hf x) (p.toEuclidean w.1) =
    q.toEuclidean (F.liftError H G x b)
  rw [Hermitian.Model.conjugate_apply, ← map_sub, ← F.graphDu_quotient H G x a]
  rfl

/-- The normal metric is the inverse Gram metric of the horizontal error.
In particular, no isometry of the quotient with the second factor is
assumed when integrating the normal energy. -/
theorem normalVelocity_inner (H : Horizontal P) (G : Horizontal Q)
    (x : X) (a c : RealT B V x) :
    let q := secondModel g (F.map x)
    let L := (firstModel g x).conjugate q (F.dv x) (hf x)
    let y := fun t => q.toEuclidean (F.liftError H G x
      (bundleD (B := B) (V := V) P.f x t))
    inner ℂ ((F.unitaryChart g hf).normalVelocity H G x a)
      ((F.unitaryChart g hf).normalVelocity H G x c) =
        inner ℂ ((gramEquiv L).symm (y a)) (y c) := by
  intro q L y
  rw [WithLp.prod_inner_apply]
  change sumMetric (WithLp.ofLp ((F.unitaryChart g hf).normalVelocity H G x a))
    (WithLp.ofLp ((F.unitaryChart g hf).normalVelocity H G x c)) = _
  rw [F.normalVelocity_formula g hf H G x a, F.normalVelocity_formula g hf H G x c]
  exact quotient_metric L _ _


/-- The two vertical summands have constant total dimension even when
their tangent-space realizations vary with the point. -/
theorem pair_finrank (H : Horizontal P) (G : Horizontal Q) (x : X) :
    Module.finrank ℂ (F.HilbertPair x) = Module.finrank ℝ V / 2 + Module.finrank ℝ W / 2 := by
  unfold HilbertPair
  rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, firstDim, firstDim,
    vertical_rank H, vertical_rank G]

/-- A single target model for all points and all morphisms between the
two bundles. This is a pointwise choice, with no regularity assertion. -/
def pairEquiv (H : Horizontal P) (G : Horizontal Q) (x : X) :
    F.HilbertPair x ≃ₗᵢ[ℂ] EuclideanSpace ℂ
      (Fin (Module.finrank ℝ V / 2 + Module.finrank ℝ W / 2)) :=
  ((stdOrthonormalBasis ℂ (F.HilbertPair x)).reindex (finCongr (F.pair_finrank H G x))).repr

end SmoothMorphism

end NonlinearBKNMorphism.Graphs
end
