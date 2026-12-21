import NonlinearBKNMorphism.Geometry.Correspondence.BundleSection
import NonlinearBKNMorphism.Geometry.Correspondence.CurvatureDirection
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal

/-!
# Hamiltonian directions from local field actions and a closed extension

The horizontal symbols of the local lifts determine the base derivatives.
The vertical parts are read off on coordinate functions. Vanishing of the
mixed coefficients of the total connection and of the Higgs pair yields
the bracket equations. The curvature potential is computed on pairs of
real lifts. Its Hamiltonian equation and the closed extension determine
a smooth correction on the base by descent.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

namespace Hamiltonian

section Forms

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

private theorem smul_left (Ω : TwoForm T) (u v : T) (r : ℝ) :
    Ω ![r • u,v] = r • Ω ![u,v] := by
  have t (x : T) : Function.update ![u,v] 0 x = ![x,v] := by
    funext i
    fin_cases i <;> simp
  simpa only [t] using Ω.map_update_smul ![u,v] 0 r u

/-- The real bilinear convention of the section and graph criteria. -/
def bilinear (Ω : TwoForm T) : T →ₗ[ℝ] T →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => Ω ![u,v])
    (fun u v w => add_left_two Ω u v w)
    (fun r u v => smul_left Ω u v r)
    (fun u v w => by
      rw [swap_two, add_left_two, swap_two Ω v u, swap_two Ω w u]
      abel)
    (fun r u v => by rw [swap_two, smul_left, swap_two Ω v u, smul_neg, neg_neg])

/-- Finite dimensionality supplies the continuity of the real form. -/
def alternating [FiniteDimensional ℝ T] (M : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (h : M.IsAlt) :
    TwoForm T where
  toFun v := M (v 0) (v 1)
  map_update_add' m i x y := by
    fin_cases i <;> simp
  map_update_smul' m i c x := by
    fin_cases i <;> simp
  map_eq_zero_of_eq' m i j he hn := by
    have e : m 0 = m 1 := by
      fin_cases i <;> fin_cases j <;> first | exact he | exact he.symm | contradiction
    rw [e]
    exact h _
  cont := by
    let c : T →L[ℝ] T →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp M)
    exact (c.continuous.comp (continuous_apply (0 : Fin 2))).clm_apply (continuous_apply 1)

end Forms

section Lie

variable {B L : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]

private theorem smul_real {T : Type*} [AddCommGroup T] [Module ℝ T] [Module ℂ T]
    [IsScalarTower ℝ ℂ T] (r : ℝ) (x : T) : r • x = (r : ℂ) • x := by
  simpa using (smul_assoc r (1 : ℂ) x).symm

/-- The real horizontal lift before shifting by the Higgs pair. -/
def real (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L) : B →ₗ[ℝ] L where
  toFun b := A b + D b
  map_add' b c := by rw [map_add, map_add]; abel
  map_smul' r b := by
    rw [smul_real r b, map_smul, map_smulₛₗ, Complex.conj_ofReal,
      ← smul_real, ← smul_real, RingHom.id_apply, smul_add]

theorem real_rotated (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L) (b : B) :
    real A D (Complex.I • b) = Complex.I • (A b - D b) := by
  change A _ + D _ = _
  rw [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg]

/-- The comoment of the real curvature at a point, as a bilinear form. -/
def bracketForm (R : B →ₗ[ℝ] L) (μ : L →ₗ[ℝ] ℝ) : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => μ ⁅R a,R b⁆)
    (fun a b c => by rw [map_add, add_lie, map_add])
    (fun r a b => by rw [map_smul, smul_real r (R a), smul_lie, ← smul_real, map_smul])
    (fun a b c => by rw [map_add, lie_add, map_add])
    (fun r a b => by rw [map_smul, smul_real r (R b), lie_smul, ← smul_real, map_smul])

def potential [FiniteDimensional ℝ B] (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L)
    (μ : L →ₗ[ℝ] ℝ) : TwoForm B :=
  alternating (bracketForm (real A D) μ)
    (fun a => by simp [bracketForm, lie_self])

theorem potential_diag [FiniteDimensional ℝ B] (A : B →ₗ[ℂ] L) (D : B →ₗ⋆[ℂ] L)
    (μ : L →ₗ[ℝ] ℝ) (b : B) :
    potential A D μ ![b,Complex.I • b] = μ (diag ⁅A b,D b⁆) := by
  change μ ⁅real A D b,real A D (Complex.I • b)⁆ = _
  rw [real_rotated, ← bracket_real_lifts]
  rfl

end Lie


variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

/-- A local action of the projectable fields at a point of the original
bundle. The two lifts are complex linear and conjugate linear, and a
single real map U determines both Higgs coefficients: Y(v) = -U(iv).
The chart at the point identifies the horizontal and vertical lifts.
The comoment need only be given on its actual domain. -/
structure Presentation (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (x : X) (F : Type u) (L E ι : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    [AddCommGroup E] [Module ℂ E] where
  atlas : FieldAtlas B F L E ι
  index : ι
  point : B × F
  mem : point ∈ (atlas.patch index).domain
  frame : P.T10 x ≃ₗ[ℂ] F
  differential : RealT B V x ≃ₗ[ℝ] B × F
  vertical : ∀ v, differential (realVertical P x v).val = (0,frame v)
  A : B →ₗ[ℂ] L
  D : B →ₗ⋆[ℂ] L
  first : ∀ b, atlas.symbol (A b) = (b,0)
  second : ∀ b, atlas.symbol (D b) = (0,b)
  horizontal : ∀ b, differential (H.lift x b) =
    (b,(atlas.patch index).coeff (real A D b) point)
  k : Submodule ℝ L
  totallyReal : ∀ z ∈ k, Complex.I • z ∈ k → z = 0
  parallel : ∀ b z, z ∈ k → ⁅real A D b,z⁆ ∈ k
  U : B →ₗ[ℝ] k
  phi : B →ₗ[ℂ] L
  psi : B →ₗ⋆[ℂ] L
  adapted : ∀ b, phi b = (U b).val + Complex.I • (-(U (Complex.I • b)).val)
  conjugate : ∀ b, psi b = -(U b).val + Complex.I • (-(U (Complex.I • b)).val)
  symbol_phi : ∀ b, atlas.symbol (phi b) = 0
  symbol_psi : ∀ b, atlas.symbol (psi b) = 0
  higgs : ∀ b, frame (θ.field x b) = (atlas.patch index).coeff (phi b) point
  bar : ∀ b, frame (θbar x (baseBar b)) = (atlas.patch index).coeff (psi b) point
  ham : Submodule ℝ L
  inclusion : k ≤ ham
  closed : ∀ p ∈ k, ∀ q ∈ k, ⁅p,q⁆ ∈ ham
  curvature : ∀ a b, ⁅real A D a, real A D b⁆ ∈ ham
  comoment : ham →ₗ[ℝ] ℝ
  equivariant : ∀ p (hp : p ∈ k) q (hq : q ∈ k),
    comoment ⟨⁅p,q⁆,closed p hp q hq⟩ =
      g.omegaRel.form x
        (realVertical P x (frame.symm ((atlas.patch index).coeff p point)))
        (realVertical P x (frame.symm ((atlas.patch index).coeff q point)))

namespace Presentation

variable {L E ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
    [AddCommGroup E] [Module ℂ E] {x : X}
    (c : Presentation g H θ θbar x F L E ι)

def ev : L →ₗ[ℂ] P.T10 x where
  toFun a := c.frame.symm ((c.atlas.patch c.index).coeff a c.point)
  map_add' a b := by rw [FieldChart.coeff_add, Pi.add_apply, map_add]
  map_smul' r a := by simp [FieldChart.coeff]

def μ : L →ₗ[ℝ] ℝ := Classical.choose (extend_on_subspace c.comoment)

theorem mu_on (z : L) (hz : z ∈ c.ham) : c.μ z = c.comoment ⟨z,hz⟩ :=
  Classical.choose_spec (extend_on_subspace c.comoment) ⟨z,hz⟩

def direction (b : B) : BundleDirection g x L where
  A := c.A b
  B := c.D b
  U := (c.U b).val
  V := -(c.U (Complex.I • b)).val
  k := c.k
  totallyReal := c.totallyReal
  u_mem := (c.U b).property
  v_mem := c.k.neg_mem (c.U _).property
  ev := c.ev
  μ := c.μ
  equivariant p hp q hq := (c.mu_on _ (c.closed p hp q hq)).trans (c.equivariant p hp q hq)

theorem field (b : B) : θ.field x b = c.ev (c.phi b) := by
  apply c.frame.injective
  rw [c.higgs]
  exact (c.frame.apply_symm_apply _).symm

theorem conjugate_field (b : B) : θbar x (baseBar b) = c.ev (c.psi b) := by
  apply c.frame.injective
  rw [c.bar]
  exact (c.frame.apply_symm_apply _).symm

/-- The total lift is represented in the same chart by the sum of the
two shifted coefficients used in the mixed curvature. -/
theorem total_lift (hs : SmoothConjugateField P θbar) (b : B) :
    c.differential ((totalConnection P H θ θbar hs).lift x b) =
      (b,(c.atlas.patch c.index).coeff (c.A b + c.phi b + (c.D b + c.psi b)) c.point) := by
  change c.differential (H.lift x b + ((realVertical P x (θ.field x b)).val +
    (realVertical P x (θbar x (baseBar b))).val)) = _
  rw [map_add, map_add, c.horizontal, c.vertical, c.vertical, c.higgs, c.bar]
  change (b,(c.atlas.patch c.index).coeff (c.A b + c.D b) c.point) + _ = _
  simp only [Prod.mk_add_mk, add_zero, FieldChart.coeff_add, Pi.add_apply]
  congr 1
  abel

def Flat : Prop := ∀ b d, c.atlas.MixedFlat (c.A b) (c.D d) (c.phi b) (c.psi d) b d

def Higgs : Prop := ∀ b d, c.atlas.MixedHiggs (c.D d) (c.phi b) d

theorem curvature_zero (h : c.Flat) (b d : B) :
    ⁅c.A b + c.phi b,c.D d + c.psi d⁆ = 0 :=
  c.atlas.bracket_flat (c.atlas.lift10 (c.first b)) (c.atlas.lift01 (c.second d))
    (c.atlas.vertical (c.symbol_phi b)) (c.atlas.vertical (c.symbol_psi d)) (h b d)

theorem pseudo_zero (h : c.Higgs) (b d : B) :
    ⁅c.phi b,c.D d⁆ = 0 :=
  c.atlas.bracket_higgs (c.atlas.vertical (c.symbol_phi b))
    (c.atlas.lift01 (c.second d)) (h b d)

theorem preserves (b : B) (z : L) (hz : z ∈ c.k) :
    ⁅c.A b + c.D b,z⁆ ∈ c.k ∧ ⁅Complex.I • (c.A b - c.D b),z⁆ ∈ c.k := by
  rw [← real_rotated]
  exact ⟨c.parallel b z hz,c.parallel _ z hz⟩

theorem curvature_comoment [FiniteDimensional ℝ B] (a b : B) :
    potential c.A c.D c.μ ![a,b] =
      c.comoment ⟨⁅real c.A c.D a, real c.A c.D b⁆,c.curvature a b⟩ :=
  c.mu_on _ (c.curvature a b)

end Presentation


variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X)
    (hΩ : Bochner.Induces g H (fun x => bilinear (Global.val Ω x)))
    (flat : ∀ x, (c x).Flat) (higgs : ∀ x, (c x).Higgs)
    [FiniteDimensional ℝ B]

/-- The comoment of the real curvature, as a form along the projection. -/
def realPotential (x : X) : TwoForm B := potential (c x).A (c x).D (c x).μ

/-- The connection as a continuous linear map at each point. -/
def lift (H : RealConnection B V P.f) (x : X) : B →L[ℝ] (B × V) :=
  LinearMap.toContinuousLinearMap (H.lift x)

/-- The full real equality on pairs of base vectors. -/
def Corrected (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ x a b, Ω x ![H.lift x a,H.lift x b] + realPotential c x ![a,b] = ζ (P.f x) ![a,b]

open Coupling.Global

include hΩ in
/-- Descent of the correction from the closed extension and the
vertical Hamiltonian equation on a product cover. -/
theorem correction (proj : Submersion (B × V) B V P.f)
    (smooth : Subfibrations.SmoothTwo Ω) (closed : Subfibrations.ClosedTwo Ω)
    (blockSmooth : Subfibrations.SmoothTwo (total (B × V) P.f (block Ω (lift (P := P) H))))
    (momentSmooth : Subfibrations.SmoothTwo (total (B × V) P.f (realPotential c)))
    (cover : HamiltonianCover V P.f Ω (lift (P := P) H) (realPotential c)) :
    ∃! ζ : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo ζ ∧ Corrected c Ω ζ := by
  refine Global.minimal_coupling proj smooth closed ?_ blockSmooth momentSmooth cover
  intro x a v hv
  exact hΩ.orthogonal x a ⟨v,hv⟩

open SmoothMorphism

/-- Realize all factor hypotheses with mixed curvature equations
tested on the local coefficient functions. The same correction works
for all directions, sections and morphisms. -/
def factors (ζ : Subfibrations.TwoForm B S) (hz : Corrected c Ω ζ)
    (m : (x : X) → Hermitian.Model (fiberHermitian P g x) (firstDim P x))
    (ind : Bochner.Induces g H (fun x => bilinear (Global.val Ω x)))
    (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs) :
    FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) m (fun x => bilinear (Global.val Ω x)) (fun s => bilinear (Global.val ζ s)) L := by
  refine bundleFactorData g H θ θbar _ _ hs ind (fun x => (c x).direction)
    ?_ ?_ ?_ ?_ ?_ ?_ m
  · intro x b
    have h := (c x).field b
    rw [(c x).adapted b] at h
    exact h
  · intro x b
    have h := (c x).conjugate_field b
    rw [(c x).conjugate b] at h
    exact h
  · exact fun x b => (c x).preserves b
  · intro x b
    have h := (c x).curvature_zero (hf x) b b
    rw [(c x).adapted b, (c x).conjugate b] at h
    exact h
  · intro x b
    have h := (c x).pseudo_zero (hg x) b b
    rw [(c x).adapted b] at h
    exact h
  · intro x b
    have h := hz x b (Complex.I • b)
    rw [realPotential, potential_diag] at h
    exact eq_neg_add_iff_add_eq.mpr ((add_comm _ _).trans h)


open Bochner MeasureTheory
open scoped Topology

variable {n : ℕ} [MeasurableSpace B] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B} {atlas : VolumeAtlas μ ν}
    {balanced : Balanced atlas n} {fr : S → Module.Basis (Fin n) ℂ B}

/-- The frame in the degree formula is the one whose coordinate
vectors enter the balanced integration formula. No continuity of
the chosen unitary frame across charts is required. -/
structure FrameCharts {atlas : VolumeAtlas μ ν} (balanced : Balanced atlas n)
    (fr : S → Module.Basis (Fin n) ℂ B) : Prop where
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (atlas.patch i).chart.symm
    (atlas.patch i).chart.target
  density : ∀ i, ContinuousOn (atlas.patch i).jac (atlas.patch i).chart.source
  first : ∀ i s, s ∈ (atlas.patch i).chart.source → ∀ r,
    Global.D B B (atlas.patch i).chart.symm ((atlas.patch i).chart s)
      (balanced.v i s r) = fr s r
  second : ∀ i s, s ∈ (atlas.patch i).chart.source → ∀ r,
    Global.D B B (atlas.patch i).chart.symm ((atlas.patch i).chart s)
      (balanced.w i s r) = Complex.I • fr s r

section Trace
variable (fc : FrameCharts balanced fr) (η : Subfibrations.TwoForm B S)

def trace (η : Subfibrations.TwoForm B S) (fr : S → Module.Basis (Fin n) ℂ B) (s : S) :=
  ∑ r, val η s ![fr s r,Complex.I • fr s r]

private def chartTrace (η : Subfibrations.TwoForm B S) (balanced : Balanced atlas n)
    (i : Fin atlas.count) (s : S) :=
  let c := atlas.patch i
  c.jac s * (∑ j, ∑ l, balanced.D i j l (c.chart s) *
    plot η c.chart.symm (c.chart s) ![atlas.basis j,atlas.basis l]) / 2

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [T2Space S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S] in
include fc in
theorem trace_in_chart (i : Fin atlas.count) (s : S) (hs : s ∈ (atlas.patch i).chart.source) :
    trace η fr s = chartTrace η balanced i s := by
  let M := plot η (atlas.patch i).chart.symm ((atlas.patch i).chart s)
  let q : B →L[ℝ] B →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (bilinear M))
  dsimp only [chartTrace]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  change _ = (atlas.patch i).jac s * ∑ j, ∑ l,
    balanced.D i j l ((atlas.patch i).chart s) * q (atlas.basis j) (atlas.basis l)
  rw [balanced.inverse i s hs q, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  let a := balanced.v i s r
  let b := balanced.w i s r
  change _ = M ![a,b] - M ![b,a]
  rw [swap_two M b a]
  dsimp only [M,a,b]
  rw [plot_eval, (atlas.patch i).chart.left_inv hs, fc.first i s hs, fc.second i s hs]
  ring

omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] [T2Space S]
    [SecondCountableTopology S] [IsManifold 𝓘(ℂ, B) 1 S] in
include fc in
theorem continuous_trace (h : Subfibrations.SmoothTwo η) : Continuous (trace η fr) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨i,hs⟩ := atlas.covers s
  let c := atlas.patch i
  have hm := c.chart.open_source.mem_nhds hs
  have hy := c.chart.map_source hs
  have hd := ((regularity_plot h c.chart.open_target (fc.smooth i)).1.contDiffAt
    (c.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have eq : trace η fr =ᶠ[𝓝 s] chartTrace η balanced i :=
    Filter.eventually_of_mem hm (fun t ht => trace_in_chart fc η i t ht)
  apply ContinuousAt.congr _ eq.symm
  apply ContinuousAt.div_const
  apply ((fc.density i).continuousAt hm).mul
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro j _
  apply tendsto_finsetSum
  intro l _
  have hc := c.chart.continuousAt hs
  exact ((balanced.smooth i j l _ hy).continuousAt.comp hc).mul
    ((pairing_differentiable hd (differentiableAt_const (atlas.basis j))
      (differentiableAt_const (atlas.basis l))).continuousAt.comp hc)

end Trace

variable (u : SmoothSection B V P.f) (A : AlmostConnection P) (D : QuotientDbar P)
    (ζ : Subfibrations.TwoForm B S)

local notation "ω₀" => (fun x => bilinear (Global.val Ω x))
local notation "ζ₀" => (fun (s : S) (v w : B) => val ζ s ![v,w])
local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "C₀" => sectionComponents P u A D θ θbar fr e₀
local notation "d₀" => (fun (s : S) (i : Fin n) =>
  BundleDirection.inModel (Presentation.direction (c (u.map s)) (fr s i)) (verticalModel g (u.map s)))

/-- Applied to the pullback and the descended form, regularity of the
trace follows from smoothness of the forms and the volume charts. -/
theorem corrected_trace (fc : FrameCharts balanced fr)
    (smooth : Subfibrations.SmoothTwo Ω) (hz : Subfibrations.SmoothTwo ζ) :
    Continuous (fun s => contraction (fr s) (sectionForm u ω₀ s - ζ₀ s)) := by
  have hp := continuous_trace fc _ (Subfibrations.SmoothTwo.pull u.smooth smooth)
  refine (hp.sub (continuous_trace fc ζ hz)).congr (fun s => ?_)
  change trace (Subfibrations.pullTwo B u.map Ω) fr s - trace ζ fr s = _
  rw [trace, trace, ← Finset.sum_sub_distrib, contraction]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [val_pull]
  rfl

variable [BorelSpace B] [OpensMeasurableSpace S] [CompactSpace S]
    [IsFiniteMeasureOnCompacts μ] [Measure.IsAddHaarMeasure ν]

include hΩ flat higgs in
/-- The section correspondence with no independent trace or direction
hypotheses. The primitive and its Hamiltonian paths are still required. -/
theorem section_correspondence (fc : FrameCharts balanced fr)
    (smooth : Subfibrations.SmoothTwo Ω) (hz : Subfibrations.SmoothTwo ζ)
    (corr : Corrected c Ω ζ) (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hn : 0 < n) (α : Primitive balanced) (hα : RealizesAlpha C₀ d₀ α) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u ω₀ - ζ₀) = 0 := by
  let p := factors c hs Ω ζ corr (verticalModel g) hΩ flat higgs
  exact bundle_section_correspondence g u H ω₀ A D θ θbar hs
    (fun s => bilinear (Global.val ζ s)) p fr μ ν hA hD hn
    (corrected_trace Ω u ζ fc smooth hz) α hα

end Hamiltonian
end NonlinearBKNMorphism.Graphs
