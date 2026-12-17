import ComplexFiberBundle.Algebra.LieAlgebras.CommutatorCurves
import ComplexFiberBundle.Algebra.LieAlgebras.ReductiveLieAlgebraSplitting
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Lemma 3.23.
The bracket is the derivative of the actual conjugation differential.
The zero-radical definition of semisimplicity implies injectivity of ad.
The previously proved central splitting gives perfectness. This makes
the commutator product a submersion in the original group.
-/

noncomputable section

open Set Filter LieAlgebra
open scoped Topology ContDiff

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieAlgebras.IdentityChart

open MatrixLie

variable {S : Type*} [Group S] [TopologicalSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local group operations in one normalized identity chart. Translates
of this chart give the group atlas. -/
def mulC (c : IdentityChart S E) (p : E × E) := c.read (c.pt p.1 * c.pt p.2)

def invC (c : IdentityChart S E) (v : E) := c.read ((c.pt v)⁻¹)

def conjugate (c : IdentityChart S E) (g : S) (v : E) :=
  c.read (g * c.pt v * g⁻¹)

/-- Holomorphic group law in identity coordinates, including changes
between left and right translates. -/
structure Holomorphic (c : IdentityChart S E) : Prop where
  mul : ContDiffAt ℂ ∞ c.mulC 0
  inv : ContDiffAt ℂ ∞ c.invC 0
  conj : ∀ g, ContDiffAt ℂ ∞ (c.conjugate g) 0

def adjoint (c : IdentityChart S E) (g : S) : E →L[ℂ] E :=
  fderiv ℂ (c.conjugate g) 0

def infinitesimal (c : IdentityChart S E) : E →L[ℂ] (E →L[ℂ] E) :=
  fderiv ℂ (fun x => c.adjoint (c.pt x)) 0

def bracket (c : IdentityChart S E) (x y : E) : E := c.infinitesimal x y

def derived (c : IdentityChart S E) : Submodule ℂ E :=
  Submodule.span ℂ {z : E | ∃ x y : E, c.bracket x y = z}

/-- A model of the tangent Lie algebra identifies the bracket with the
one obtained by differentiating conjugation in the given chart. -/
def Models (c : IdentityChart S E) {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (i : L ≃ₗ[ℂ] E) : Prop := ∀ x y : L, i ⁅x,y⁆ = c.bracket (i x) (i y)

variable [IsTopologicalGroup S]

theorem conjugateTendsto (c : IdentityChart S E) (g : S) :
    Tendsto (fun v => g * c.pt v * g⁻¹) (𝓝 0) (𝓝 1) := by
  have h : Continuous (fun a : S => g * a * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  simpa only [Function.comp_def,mul_one,mul_inv_cancel] using (h.tendsto 1).comp c.toOne

private theorem jointConjugation {c : IdentityChart S E} (h : c.Holomorphic) :
    ContDiffAt ℂ ∞ (fun p : E × E => c.conjugate (c.pt p.1) p.2) 0 := by
  let u : E × E → E × E := fun p => (c.mulC p,c.invC p.1)
  have hu : ContDiffAt ℂ ∞ u 0 :=
    h.mul.prodMk (ContDiffAt.comp (g := c.invC) (f := @Prod.fst E E) 0
      h.inv contDiff_fst.contDiffAt)
  have hu0 : u 0 = 0 := by
    change (c.read (c.pt 0 * c.pt 0),c.read ((c.pt 0)⁻¹)) = ((0 : E),(0 : E))
    rw [c.pt_zero,one_mul,inv_one,c.read_one]
  have hm : ContDiffAt ℂ ∞ c.mulC (u 0) := by
    rw [hu0]
    exact h.mul
  have t1 : Tendsto (fun p : E × E => c.pt p.1) (𝓝 0) (𝓝 1) :=
    c.toOne.comp (continuous_fst.tendsto (0 : E × E))
  have t2 : Tendsto (fun p : E × E => c.pt p.2) (𝓝 0) (𝓝 1) :=
    c.toOne.comp (continuous_snd.tendsto (0 : E × E))
  have ti : Tendsto (fun p : E × E => (c.pt p.1)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [inv_one] using t1.inv
  apply (hm.comp 0 hu).congr_of_eventuallyEq
  filter_upwards [(mulOne t1 t2).eventually c.pt_read,ti.eventually c.pt_read]
    with p hp hq
  change c.read (c.pt p.1 * c.pt p.2 * (c.pt p.1)⁻¹) =
    c.read (c.pt (c.read (c.pt p.1 * c.pt p.2)) * c.pt (c.read ((c.pt p.1)⁻¹)))
  rw [hp,hq]

theorem adjointSmooth {c : IdentityChart S E} (h : c.Holomorphic) :
    ContDiffAt ℂ ∞ (fun x => c.adjoint (c.pt x)) 0 := by
  let f : E → E → E := fun x y => c.conjugate (c.pt x) y
  have hf : ContDiffAt ℂ ∞ (Function.uncurry f) ((0 : E),(0 : E)) :=
    jointConjugation h
  exact ContDiffAt.fderiv (f := f) (g := fun _ : E => (0 : E))
    hf contDiffAt_const (by simp)

theorem orbitDeriv {c : IdentityChart S E} (h : c.Holomorphic) (y : E) :
    HasFDerivAt (fun x => c.adjoint (c.pt x) y)
      ((ContinuousLinearMap.apply ℂ E y).comp c.infinitesimal) 0 :=
  (ContinuousLinearMap.apply ℂ E y).hasFDerivAt.comp 0
    ((adjointSmooth h).differentiableAt (by simp)).hasFDerivAt

/-- Conjugation acts functorially on tangent vectors. -/
def adjointHom (c : IdentityChart S E) (h : c.Holomorphic) : S →* (E →L[ℂ] E) where
  toFun := c.adjoint
  map_one' := by
    have he : c.conjugate 1 =ᶠ[𝓝 0] id := by
      filter_upwards [c.read_pt] with v hv
      simp only [conjugate,one_mul,inv_one,mul_one,hv,id_eq]
    have hd : HasFDerivAt (id : E → E) (ContinuousLinearMap.id ℂ E) 0 :=
      (ContinuousLinearMap.id ℂ E).hasFDerivAt
    exact (hd.congr_of_eventuallyEq he).fderiv
  map_mul' := by
    intro a b
    have hd (g : S) : HasFDerivAt (c.conjugate g) (c.adjoint g) 0 :=
      ((h.conj g).differentiableAt (by simp)).hasFDerivAt
    have ha : HasFDerivAt (c.conjugate a) (c.adjoint a) (c.conjugate b 0) := by
      simp only [conjugate,c.pt_zero,mul_one,mul_inv_cancel,c.read_one]
      exact hd a
    have he : c.conjugate (a*b) =ᶠ[𝓝 0] c.conjugate a ∘ c.conjugate b := by
      filter_upwards [(conjugateTendsto c b).eventually c.pt_read] with v hv
      change c.read (a*b*c.pt v*(a*b)⁻¹) =
        c.read (a*c.pt (c.read (b*c.pt v*b⁻¹))*a⁻¹)
      rw [hv]
      simp only [mul_inv_rev,mul_assoc]
    exact ((ha.comp 0 (hd b)).congr_of_eventuallyEq he).fderiv

/-- Zero radical gives perfectness and an actual open set of products
of commutators. The proof uses only the differential of the adjoint
representation, so no linearity hypothesis on the group is needed. -/
theorem semisimpleLocal [FiniteDimensional ℂ E]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (c : IdentityChart S E) (h : c.Holomorphic)
    (i : L ≃ₗ[ℂ] E) (hi : c.Models i) (hr : radical ℂ L = ⊥) :
    c.derived = ⊤ ∧
    ∃ X : E → S, c.Exponential X ∧
      (∀ᶠ s in 𝓝 (1 : S), s ∈ words S) ∧
      ∃ I : LieIdeal ℂ L, I.toSubmodule = ⊤ ∧ LieAlgebra.IsSemisimple ℂ I ∧
        ∃ k : I ≃ₗ[ℂ] E, c.Models k := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hc : center ℂ L = ⊥ := by
    apply le_bot_iff.mp
    rw [← hr]
    exact LieAlgebra.center_le_radical ℂ L
  have centerZero (z : L) (hz : z ∈ center ℂ L) : z = 0 := by
    rw [hc] at hz
    simpa using hz
  obtain ⟨I,hIs,hsem,_,e,he,_⟩ :=
    NzLean.HolomorphicConnections.centralDerivedSplitting L (hr.trans hc.symm)
  have htop : I.toSubmodule = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨z,d⟩,rfl⟩ := e.surjective x
    rw [he,centerZero z z.property,zero_add]
    exact d.property
  have hspan : Submodule.span ℂ {w : L | ∃ x y : L, ⁅x,y⁆ = w} = ⊤ :=
    hIs.symm.trans htop
  have hderived : c.derived = ⊤ := by
    have hle : Submodule.span ℂ {w : L | ∃ x y : L, ⁅x,y⁆ = w} ≤
        c.derived.comap i.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      change i ⁅x,y⁆ ∈ c.derived
      unfold derived
      exact Submodule.subset_span ⟨i x,i y,(hi x y).symm⟩
    rw [hspan] at hle
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := i.surjective v
    exact hle (show x ∈ (⊤ : Submodule ℂ L) from trivial)
  let J := c.infinitesimal
  have act (x y : L) : J (i x) (i y) = i ⁅x,y⁆ := (hi x y).symm
  have hj : Function.Injective J := by
    intro x y hxy
    obtain ⟨z,hz⟩ := i.surjective (x-y)
    have hJ : J (i z) = 0 := by rw [hz,map_sub,hxy,sub_self]
    have hz' (u : L) : ⁅z,u⁆ = 0 := by
      apply i.injective
      rw [← act z u,hJ]
      exact (map_zero i).symm
    have hh : z ∈ center ℂ L := by
      change ∀ u : L, ⁅u,z⁆ = 0
      intro u
      rw [← lie_skew,hz' u,neg_zero]
    apply sub_eq_zero.mp
    rw [← hz,centerZero z hh,map_zero]
  have hb (x y : L) : J (i ⁅x,y⁆) = J (i x) * J (i y) - J (i y) * J (i x) := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨z,rfl⟩ := i.surjective v
    change J (i ⁅x,y⁆) (i z) = J (i x) (J (i y) (i z)) - J (i y) (J (i x) (i z))
    rw [act ⁅x,y⁆ z,act y z,act x z,act x ⁅y,z⁆,act y ⁅x,z⁆,← map_sub]
    exact congrArg i (eq_sub_of_add_eq (leibniz_lie x y z).symm)
  let ρ := c.adjointHom h
  have hcρ : ContDiffAt ℂ ∞ (fun x => ρ (c.pt x)) 0 := adjointSmooth h
  have hdρ : HasFDerivAt (fun x => ρ (c.pt x)) J 0 :=
    (hcρ.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨cover,X,hX,hXρ⟩ := localRepresentation c ρ J hj hcρ hdρ
  have hv : ∀ v, J v ∈ velocities ρ (words S) := by
    have hle : Submodule.span ℂ {w : L | ∃ x y : L, ⁅x,y⁆ = w} ≤
        (velocities ρ (words S)).comap (J.toLinearMap.comp i.toLinearMap) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      change J (i ⁅x,y⁆) ∈ velocities ρ (words S)
      rw [hb]
      exact bracketVelocity ρ J X hX.zero hX.cont hXρ (i x) (i y)
    rw [hspan] at hle
    intro v
    obtain ⟨x,rfl⟩ := i.surjective v
    exact hle (show x ∈ (⊤ : Submodule ℂ L) from trivial)
  obtain ⟨d,hd0,hdm,hdt,hdc,hdd⟩ := coordinateProduct ρ (words S) J hv
  have hn : ∀ᶠ s in 𝓝 (1 : S), s ∈ words S := by
    filter_upwards [cover d hd0 hdt hdc.contDiffAt hdd] with s hs
    obtain ⟨v,rfl⟩ := hs
    exact hdm v
  have hbi : Function.Bijective I.toSubmodule.subtype := by
    refine ⟨fun _ _ heq => Subtype.ext heq,?_⟩
    intro x
    have hx : x ∈ I.toSubmodule := by rw [htop]; exact trivial
    exact ⟨⟨x,hx⟩,rfl⟩
  let k : I ≃ₗ[ℂ] E := (LinearEquiv.ofBijective I.toSubmodule.subtype hbi).trans i
  refine ⟨hderived,X,hX,hn,I,htop,hsem,k,?_⟩
  intro x y
  exact hi (x : L) (y : L)

end ComplexFiberBundle.Algebra.LieAlgebras.IdentityChart

end
