import ComplexFiberBundle.Geometry.GaugeTheory.HitchinHolonomyGaugeConverse
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! # Recovering a gauge variation from based loop derivatives -/

noncomputable section

open CategoryTheory

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {X A : Type*} [Groupoid X] [Ring A]

/-- A framed transport on the path groupoid and its first variation.
The order of the transport factors is the order of composition of
linear maps. -/
structure TransportVariation (X A : Type*) [Groupoid X] [Ring A] where
  transport : ∀ {x y : X}, (x ⟶ y) → Aˣ
  transport_id : ∀ x, transport (𝟙 x) = 1
  transport_comp : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z),
    transport (f ≫ g) = transport g * transport f
  variation : ∀ {x y : X}, (x ⟶ y) → A
  variation_comp : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z),
    variation (f ≫ g) = variation g * (transport f : A) + (transport g : A) * variation f

namespace TransportVariation

variable (D : TransportVariation X A)

theorem variation_id (x : X) : D.variation (𝟙 x) = 0 := by
  have h := D.variation_comp (𝟙 x) (𝟙 x)
  simp only [Category.id_comp,D.transport_id,Units.val_one,mul_one,one_mul] at h
  exact (add_left_cancel (by simpa only [add_zero] using h) : (0 : A) = D.variation (𝟙 x)).symm

/-- Given one path from the base point to each object, based loop
commutators are equivalent to one gauge on the whole transport groupoid.
The gauge is uniquely determined by its value at the base point. -/
theorem existsUnique_gauge_iff_loop_commutator (b : X) (q : A)
    (paths : ∀ x : X, b ⟶ x) :
    (∀ ℓ : b ⟶ b, D.variation ℓ = q * (D.transport ℓ : A) - (D.transport ℓ : A) * q) ↔
      ∃! z : X → A, z b = q ∧ ∀ {x y : X} (f : x ⟶ y),
        D.variation f = z y * (D.transport f : A) - (D.transport f : A) * z x := by
  constructor
  · intro loop
    let z : X → A := fun x =>
      (D.variation (paths x) + (D.transport (paths x) : A) * q) * (↑(D.transport (paths x))⁻¹ : A)
    have right (x : X) :
        z x * (D.transport (paths x) : A) = D.variation (paths x) + (D.transport (paths x) : A) * q := by
      dsimp only [z]
      rw [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
    have cancel_right (x : X) {v w : A}
        (h : v * (D.transport (paths x) : A) = w * (D.transport (paths x) : A)) : v = w := by
      have hh := congrArg (fun a : A => a * (↑(D.transport (paths x))⁻¹ : A)) h
      simpa only [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using hh
    have base : z b = q := by
      apply cancel_right b
      rw [right,loop (paths b),sub_add_cancel]
    have onPath {x y : X} (f : x ⟶ y) :
        D.variation f = z y * (D.transport f : A) - (D.transport f : A) * z x := by
      let ℓ : b ⟶ b := paths x ≫ f ≫ Groupoid.inv (paths y)
      have same : ℓ ≫ paths y = paths x ≫ f := by simp [ℓ,Category.assoc]
      have transport : (D.transport (paths y) : A) * (D.transport ℓ : A) =
          (D.transport f : A) * (D.transport (paths x) : A) := by
        simpa only [D.transport_comp,Units.val_mul] using congrArg (fun p : b ⟶ y => (D.transport p : A)) same
      have var : D.variation (paths y) * (D.transport ℓ : A) +
          (D.transport (paths y) : A) * D.variation ℓ =
          D.variation f * (D.transport (paths x) : A) +
          (D.transport f : A) * D.variation (paths x) := by
        simpa only [D.variation_comp] using congrArg (fun p : b ⟶ y => D.variation p) same
      apply cancel_right x
      calc
        D.variation f * (D.transport (paths x) : A) =
            D.variation (paths y) * (D.transport ℓ : A) +
            (D.transport (paths y) : A) * D.variation ℓ -
            (D.transport f : A) * D.variation (paths x) := by rw [var,add_sub_cancel_right]
        _ = (D.variation (paths y) + (D.transport (paths y) : A) * q) * (D.transport ℓ : A) -
            (D.transport f : A) * (D.variation (paths x) + (D.transport (paths x) : A) * q) := by
          rw [loop ℓ,mul_sub,← mul_assoc (D.transport (paths y) : A) (D.transport ℓ : A) q,transport]
          noncomm_ring
        _ = (z y * (D.transport f : A) - (D.transport f : A) * z x) *
            (D.transport (paths x) : A) := by
          rw [← right y, ← right x, mul_assoc (z y), transport]
          noncomm_ring
    refine ⟨z,⟨base,@onPath⟩,?_⟩
    intro w hw
    funext x
    apply cancel_right x
    rw [right,hw.2 (paths x),hw.1,sub_add_cancel]
  · rintro ⟨z,⟨hb,hz⟩,_⟩ ℓ
    simpa only [hb] using hz ℓ

/-- The loop commutator condition needs only be checked on a
generating set of based loops. The defect from a commutator obeys
the same product law as the transport variation. -/
theorem loop_commutator_of_generators (b : X) (q : A) (generators : Set (End b))
    (generates : Subgroup.closure generators = ⊤)
    (onGenerators : ∀ f ∈ generators,
      D.variation f.asHom = q * (D.transport f.asHom : A) - (D.transport f.asHom : A) * q)
    (f : End b) : D.variation f.asHom = q * (D.transport f.asHom : A) - (D.transport f.asHom : A) * q := by
  let residual : End b → A := fun f => D.variation f.asHom - (q * (D.transport f.asHom : A) - (D.transport f.asHom : A) * q)
  have identity : residual 1 = 0 := by
    change D.variation (𝟙 b) - (q * (D.transport (𝟙 b) : A) - (D.transport (𝟙 b) : A) * q) = 0
    rw [D.variation_id,D.transport_id]
    simp
  have product (x y : End b) :
      residual (x * y) = residual x * (D.transport y.asHom : A) + (D.transport x.asHom : A) * residual y := by
    change D.variation (y.asHom ≫ x.asHom) - (q * (D.transport (y.asHom ≫ x.asHom) : A) - (D.transport (y.asHom ≫ x.asHom) : A) * q) = _
    rw [D.variation_comp, D.transport_comp, Units.val_mul]
    dsimp only [residual]
    noncomm_ring
  let good : Subgroup (End b) :=
    { carrier := {x | residual x = 0}
      one_mem' := identity
      mul_mem' := by
        intro x y hx hy
        change residual x = 0 at hx
        change residual y = 0 at hy
        change residual (x * y) = 0
        rw [product,hx,hy,zero_mul,mul_zero,add_zero]
      inv_mem' := by
        intro x hx
        change residual x = 0 at hx
        change residual x⁻¹ = 0
        have eq := product x⁻¹ x
        rw [inv_mul_cancel,identity,hx,mul_zero,add_zero] at eq
        have right := congrArg (fun a => a * (↑(D.transport x.asHom)⁻¹ : A)) eq.symm
        simpa only [zero_mul,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] using right }
  have sub : Subgroup.closure generators ≤ good :=
    (Subgroup.closure_le good).mpr fun x hx => sub_eq_zero.mpr (onGenerators x hx)
  have mem : f ∈ Subgroup.closure generators := by rw [generates]; exact Subgroup.mem_top f
  exact sub_eq_zero.mp (sub mem)


end TransportVariation

/-- On a path-connected space the criterion applies to its actual
fundamental groupoid, with a choice of path to each object. -/
theorem TransportVariation.existsUnique_gauge_iff_fundamentalLoops
    {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (D : TransportVariation (FundamentalGroupoid M) A)
    (b : FundamentalGroupoid M) (q : A) :
    (∀ ℓ : b ⟶ b, D.variation ℓ = q * (D.transport ℓ : A) - (D.transport ℓ : A) * q) ↔
      ∃! z : FundamentalGroupoid M → A, z b = q ∧
        ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
          D.variation f = z y * (D.transport f : A) - (D.transport f : A) * z x := by
  apply D.existsUnique_gauge_iff_loop_commutator b q
  intro x
  exact ⟦PathConnectedSpace.somePath ((FundamentalGroupoid.equiv M) b) ((FundamentalGroupoid.equiv M) x)⟧

/-- The gauge criterion on the fundamental groupoid uses only the
derivatives of the chosen based generators. -/
theorem TransportVariation.existsUnique_gauge_iff_fundamentalGenerators
    {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (D : TransportVariation (FundamentalGroupoid M) A)
    (b : FundamentalGroupoid M) (q : A) (generators : Set (End b))
    (generates : Subgroup.closure generators = ⊤) :
    (∀ ℓ ∈ generators, D.variation ℓ.asHom = q * (D.transport ℓ.asHom : A) - (D.transport ℓ.asHom : A) * q) ↔
      ∃! z : FundamentalGroupoid M → A, z b = q ∧
        ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
          D.variation f = z y * (D.transport f : A) - (D.transport f : A) * z x := by
  rw [← D.existsUnique_gauge_iff_fundamentalLoops b q]
  exact ⟨fun h ℓ => D.loop_commutator_of_generators b q generators generates h (.of ℓ),
    fun h ℓ _ => h ℓ.asHom⟩

section Differentiable

variable {X A : Type*} [Groupoid X] [NormedRing A] [NormedAlgebra ℝ A]

/-- Differentiating the multiplicative law of a family of actual
transports gives a transport variation on the groupoid. -/
def TransportVariation.ofFamily
    (ρ : ∀ {x y : X}, (x ⟶ y) → ℝ → Aˣ)
    (id_eq : ∀ x t, ρ (𝟙 x) t = 1)
    (comp_eq : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z) t, ρ (f ≫ g) t = ρ g t * ρ f t)
    (δ : ∀ {x y : X}, (x ⟶ y) → A)
    (derivative : ∀ {x y : X} (f : x ⟶ y), HasDerivAt (fun t => (ρ f t : A)) (δ f) 0) :
    TransportVariation X A where
  transport f := ρ f 0
  transport_id x := id_eq x 0
  transport_comp f g := comp_eq f g 0
  variation := δ
  variation_comp f g := (derivative (f ≫ g)).unique
    (((derivative g).mul (derivative f)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg (fun u : Aˣ => (u : A)) (comp_eq f g t)))

end Differentiable

end NonlinearHodge.PaperGeometry.RelativeHolonomy
