import ComplexFiberBundle.Geometry.GaugeTheory.FixedMonodromyHasInnerDerivative
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Joint moduli spaces of stable Higgs bundles, proof of
Proposition 6.25, and CTW25, Lemma 5.12.

The marked Betti coordinate is a representation on based loops modulo
simultaneous conjugation. We differentiate the actual change of initial
frame to obtain the vertical tangent space. The construction here uses
no differential of an adjoint section on the surface.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open NzLean.VariationNonabelianHodgeStructure.FixedMonodromyHasInnerDerivative

namespace ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]

def identityDifferential (f : G → G) : V →L[ℂ] V :=
  fderiv ℂ (fun x => chartAt V (1 : G) (f ((chartAt V (1 : G)).symm x)))
    (chartAt V (1 : G) 1)

def adjoint (g : G) : V →L[ℂ] V :=
  identityDifferential V (fun a => g * a * g⁻¹)

/-- The normalized orbit map sends a to a⁻¹ g a g⁻¹. -/
def frameTangent (g : G) : V →L[ℝ] V :=
  (identityDifferential V (fun a => a⁻¹ * g * a * g⁻¹)).restrictScalars ℝ

variable {V}

structure AtUnit (a : ℝ → G) (u : V) : Prop where
  start : a 0 = 1
  continuous : ContinuousAt a 0
  rate : HasDerivAt (fun t => chartAt V (1 : G) (a t)) u 0

private theorem chart_diff {f : G → G}
    (hf : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ f) (h1 : f 1 = 1) :
    DifferentiableAt ℂ
      (fun x => chartAt V (1 : G) (f ((chartAt V (1 : G)).symm x)))
      (chartAt V (1 : G) 1) := by
  have hd := (contMDiffAt_iff.mp (hf.contMDiffAt (x := (1 : G)))).2
  have hr : Set.range 𝓘(ℂ,V) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [hr, contDiffWithinAt_univ] at hd
  change ContDiffAt ℂ ∞
    (fun x : V => chartAt V (f 1) (f ((chartAt V (1 : G)).symm x)))
    (chartAt V (1 : G) 1) at hd
  rw [h1] at hd
  exact hd.differentiableAt (by simp)

private theorem mul_chart_diff :
    DifferentiableAt ℂ
      (fun x : V × V => chartAt V (1 : G)
        ((chartAt V (1 : G)).symm x.1 * (chartAt V (1 : G)).symm x.2))
      (chartAt V (1 : G) 1, chartAt V (1 : G) 1) := by
  have hm : ContMDiff ((𝓘(ℂ,V)).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) ∞
      (fun x : G × G => x.1 * x.2) := contMDiff_mul 𝓘(ℂ,V) ∞
  have hd := (contMDiffAt_iff.mp
    (hm.contMDiffAt (x := ((1 : G), (1 : G))))).2
  have hr : Set.range ((𝓘(ℂ,V)).prod 𝓘(ℂ,V)) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  rw [hr, contDiffWithinAt_univ] at hd
  change ContDiffAt ℂ ∞
    (fun x : V × V => chartAt V ((1 : G) * 1)
      ((chartAt V (1 : G)).symm x.1 * (chartAt V (1 : G)).symm x.2))
    (chartAt V (1 : G) 1, chartAt V (1 : G) 1) at hd
  rw [one_mul] at hd
  exact hd.differentiableAt (by simp)

namespace AtUnit

variable {a b : ℝ → G} {u v : V}

private theorem in_chart (ha : AtUnit a u) :
    ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ (chartAt V (1 : G)).source := by
  have h : a 0 ∈ (chartAt V (1 : G)).source := by
    rw [ha.start]
    exact mem_chart_source V _
  exact ha.continuous.preimage_mem_nhds
    ((chartAt V (1 : G)).open_source.mem_nhds h)

theorem mapped (ha : AtUnit a u) (f : G → G)
    (hf : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ f) (h1 : f 1 = 1) :
    AtUnit (fun t => f (a t)) (identityDifferential V f u) := by
  refine ⟨(congrArg f ha.start).trans h1,
    hf.continuous.continuousAt.comp ha.continuous, ?_⟩
  have hd := ((chart_diff hf h1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 ha.rate (by simp only [ha.start])
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ha.in_chart] with t ht
  change chartAt V (1 : G) (f (a t)) = chartAt V (1 : G)
    (f ((chartAt V (1 : G)).symm (chartAt V (1 : G) (a t))))
  rw [(chartAt V (1 : G)).left_inv ht]

theorem conjugated (ha : AtUnit a u) (g : G) :
    AtUnit (fun t => g * a t * g⁻¹) (adjoint V g u) := by
  have h : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : G => g) := contMDiff_const
  have k : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : G => g⁻¹) := contMDiff_const
  have d : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun x : G => x) := contMDiff_id
  exact ha.mapped (fun x => g * x * g⁻¹) ((h.mul d).mul k) (by simp)

/-- The differential of multiplication at the identity pair is addition.
The two partial differentials are computed on the two coordinate axes. -/
theorem times (ha : AtUnit a u) (hb : AtUnit b v) :
    AtUnit (fun t => a t * b t) (u + v) := by
  let c := chartAt V (1 : G)
  let m : V × V → V := fun p => c (c.symm p.1 * c.symm p.2)
  let L := fderiv ℝ m (c 1, c 1)
  have dm : HasFDerivAt m L (c 1, c 1) :=
    ((mul_chart_diff (V := V) (G := G)).restrictScalars ℝ).hasFDerivAt
  have aux {r s : ℝ → G} {x y : V} (hr : AtUnit r x) (hs : AtUnit s y) :
      AtUnit (fun t => r t * s t) (L (x,y)) := by
    refine ⟨by rw [hr.start, hs.start, one_mul], hr.continuous.mul hs.continuous, ?_⟩
    have dp : HasDerivAt (fun t => (c (r t), c (s t))) (x,y) 0 := by
      have h := (hr.rate.hasFDerivAt.prodMk hs.rate.hasFDerivAt).hasDerivAt
      change HasDerivAt (fun t => (c (r t), c (s t)))
        ((1 : ℝ) • x, (1 : ℝ) • y) 0 at h
      simpa only [one_smul] using h
    have hd := dm.comp_hasDerivAt_of_eq 0 dp (by simp only [hr.start, hs.start])
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hr.in_chart, hs.in_chart] with t ht kt
    change c (r t * s t) = c (c.symm (c (r t)) * c.symm (c (s t)))
    rw [c.left_inv ht, c.left_inv kt]
  have unit : AtUnit (fun _ : ℝ => (1 : G)) (0 : V) :=
    ⟨rfl, continuousAt_const, hasDerivAt_const (0 : ℝ) _⟩
  have hl : AtUnit a (L (u,0)) := by simpa only [mul_one] using aux ha unit
  have hr : AtUnit b (L (0,v)) := by simpa only [one_mul] using aux unit hb
  have he : L (u,v) = u + v := by
    calc
      L (u,v) = L ((u,0) + (0,v)) :=
        congrArg L (Prod.ext (add_zero u).symm (zero_add v).symm)
      _ = _ := by rw [map_add, hl.rate.unique ha.rate, hr.rate.unique hb.rate]
  rw [← he]
  exact aux ha hb

end AtUnit

private theorem exists_unit_curve (u : V) : ∃ a : ℝ → G, AtUnit a u := by
  let c := chartAt V (1 : G)
  let l : ℝ → V := fun t => c 1 + t • u
  have h1 : (1 : G) ∈ c.source := mem_chart_source V _
  have hs : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight u
    have h : HasDerivAt (fun t : ℝ => t • u) ((1 : ℝ) • u) 0 :=
      L.hasFDerivAt.hasDerivAt
    simpa only [one_smul] using h
  have hl : HasDerivAt l u 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (c 1)).add hs
    rw [zero_add] at h
    exact h
  have h0 : l 0 = c 1 := by simp [l]
  have hm : l 0 ∈ c.target := h0.symm ▸ c.map_source h1
  refine ⟨fun t => c.symm (l t), ?_, (c.symm.continuousAt hm).comp hl.continuousAt, ?_⟩
  · rw [h0, c.left_inv h1]
  · refine hl.congr_of_eventuallyEq ?_
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hm)] with t ht
    exact c.right_inv ht

/-- The adjoint action used in parallel frames is a representation.
Both identities follow by differentiating actual conjugations. -/
theorem adjoint_one_apply (u : V) : adjoint V (1 : G) u = u := by
  obtain ⟨a,ha⟩ := exists_unit_curve (G := G) u
  have h : AtUnit a (adjoint V (1 : G) u) := by
    simpa only [one_mul, inv_one, mul_one] using ha.conjugated (1 : G)
  exact h.rate.unique ha.rate

theorem adjoint_product (g h : G) (u : V) :
    adjoint V (g * h) u = adjoint V g (adjoint V h u) := by
  obtain ⟨a,ha⟩ := exists_unit_curve (G := G) u
  have d := ha.conjugated (g * h)
  have e : (fun t => g * h * a t * (g * h)⁻¹) =
      fun t => g * (h * a t * h⁻¹) * g⁻¹ := by
    funext t
    simp only [mul_inv_rev, mul_assoc]
  rw [e] at d
  exact d.rate.unique ((ha.conjugated h).conjugated g).rate

theorem AtUnit.inverted {a : ℝ → G} {u : V} (ha : AtUnit a u) :
    AtUnit (fun t => (a t)⁻¹) (-u) := by
  have hi : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun g : G => g⁻¹) :=
    contMDiff_inv 𝓘(ℂ,V) ∞
  have hb := ha.mapped (fun g : G => g⁻¹) hi (by simp)
  let w := identityDifferential V (fun g : G => g⁻¹) u
  have hz : AtUnit (fun _ : ℝ => (1 : G)) (u + w) := by
    simpa only [mul_inv_cancel] using ha.times hb
  have he : u + w = 0 := hz.rate.unique
    (hasDerivAt_const (0 : ℝ) (chartAt V (1 : G) 1))
  have hw : w = -u := by
    calc
      w = u + w - u := by abel
      _ = -u := by rw [he, zero_sub]
  rw [← hw]
  exact hb

variable (V) {X : Type*} [TopologicalSpace X] {p : X}

def frameDifferential (ρ : Path p p → G) : V →ₗ[ℝ] (Path p p → V) where
  toFun u γ := frameTangent V (ρ γ) u
  map_add' u v := funext fun γ => map_add (frameTangent V (ρ γ)) u v
  map_smul' t u := funext fun γ => map_smul (frameTangent V (ρ γ)) t u

theorem frameDifferential_apply (ρ : Path p p → G) (u : V) (γ : Path p p) :
    frameDifferential V ρ u γ = adjoint V (ρ γ) u - u := by
  let g := ρ γ
  let f : G → G := fun x => x⁻¹ * g * x * g⁻¹
  have hi : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun x : G => x⁻¹) := contMDiff_inv 𝓘(ℂ,V) ∞
  have hg : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : G => g) := contMDiff_const
  have hk : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : G => g⁻¹) := contMDiff_const
  have hid : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun x : G => x) := contMDiff_id
  have hf : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ f := ((hi.mul hg).mul hid).mul hk
  obtain ⟨a, ha⟩ := exists_unit_curve (G := G) u
  have h := ha.times (ha.mapped f hf (by simp [f]))
  have he : (fun t => a t * f (a t)) = (fun t => g * a t * g⁻¹) := by
    funext t
    simp only [f, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [he] at h
  change identityDifferential V f u = adjoint V g u - u
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.rate.unique (ha.conjugated g).rate

def rightVelocity (H : ℝ → Path p p → G) (γ : Path p p) : V :=
  deriv (fun t => chartAt V (1 : G) (H t γ * (H 0 γ)⁻¹)) 0

/-- The ambient quotient contains the velocity classes of representations.
The relations among the loops restrict which velocities occur. -/
def characterVelocity (H : ℝ → Path p p → G) :=
  (LinearMap.range (frameDifferential V (H 0))).mkQ (rightVelocity V H)

theorem constant_character (ρ : Path p p → G) :
    characterVelocity V (fun _ : ℝ => ρ) = 0 := by
  have h : rightVelocity V (fun _ : ℝ => ρ) = 0 := by
    funext γ
    exact (hasDerivAt_const (0 : ℝ) (chartAt V (1 : G) (ρ γ * (ρ γ)⁻¹))).deriv
  unfold characterVelocity
  rw [h, map_zero]

/-- A fixed conjugacy class has stationary Betti coordinate even when
no differentiable choice of simultaneous conjugators is supplied. -/
theorem fixed_character [ConnectedSpace G] [FiniteDimensional ℝ V]
    (H : ℝ → Path p p → G) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (smooth : ∀ γ, ∀ t ∈ U, ContinuousAt (fun r => H r γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V (H t γ) (H r γ)) t)
    (fixed : ∀ t ∈ U, ∃ a : G, ∀ γ, H t γ = a⁻¹ * H 0 γ * a) :
    characterVelocity V H = 0 := by
  obtain ⟨v, hv⟩ := simultaneousInnerDerivative H hU smooth fixed
  rw [characterVelocity, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(show V from v), ?_⟩
  funext γ
  rw [frameDifferential_apply]
  exact (hv γ).symm

/-- Equality with the velocity of the fixed marked representation
produces one infinitesimal frame change for all loops. -/
theorem inner_of_horizontal (H : ℝ → Path p p → G)
    (h : characterVelocity V H = characterVelocity V (fun _ : ℝ => H 0)) :
    ∃ u : V, ∀ γ, rightVelocity V H γ = adjoint V (H 0 γ) u - u := by
  rw [constant_character] at h
  rw [characterVelocity, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨u, fun γ => ?_⟩
  rw [← frameDifferential_apply]
  exact (congrFun hu γ).symm

end ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent

end
