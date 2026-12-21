import NonlinearBKNMorphism.Examples.EllipticSections.AffineSuspension
import NonlinearBKNMorphism.Examples.EllipticSections.RegularRepresentation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Fundamental groups and translation holonomy of elliptic suspensions

The endpoint difference of an arbitrary lift determines the two integer
winding numbers. This identifies the genuine fundamental group, computes
horizontal transport of loops in both suspensions, and identifies the
algebraic closures of the resulting representations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Monodromy
open Subexamples.Conic.Elliptic Set unitInterval
open scoped Manifold NonlinearBKNMorphism.Examples.EllipticSections.Affine
variable (L : PeriodPair)

def periods : (ℤ × ℤ) →+ group L where
  toFun n := ⟨shift L n,(QuotientAddGroup.eq_zero_iff (N := group L) _).mp (shift_zero L n)⟩
  map_zero' := by apply Subtype.ext; simp [shift]
  map_add' n m := by
    apply Subtype.ext
    change shift L (n+m) = shift L n + shift L m
    simp [shift,add_smul]
    abel

theorem shift_coords (n : ℤ × ℤ) :
    (L.basis.coord 0 (shift L n),L.basis.coord 1 (shift L n)) = ((n.1:ℝ),(n.2:ℝ)) := by
  rw [shift,← L.basis_zero,← L.basis_one]
  simp only [map_add,map_zsmul,Module.Basis.coord_apply,Module.Basis.repr_self]
  simp

theorem periods_bijective : Function.Bijective (periods L) := by
  constructor
  · intro m n h
    have he : shift L m = shift L n := congrArg Subtype.val h
    have hh := shift_coords L m
    rw [he,shift_coords] at hh
    simp only [Prod.mk.injEq,Int.cast_inj] at hh
    exact Prod.ext hh.1.symm hh.2.symm
  · rintro ⟨x,hx⟩
    obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp (show x ∈ L.lattice from hx)
    refine ⟨(m,n),Subtype.ext ?_⟩
    change shift L _ = x
    simpa [shift,zsmul_eq_mul] using he

def basisEquiv : ℤ × ℤ ≃+ group L := AddEquiv.ofBijective (periods L) (periods_bijective L)

def windingIso (x : Base L) :
    FundamentalGroup (Base L) x ≃* Multiplicative (ℤ × ℤ) :=
  ((covering L).fundamentalGroupEquiv (x := x)
    ⟨_,((covering L).surjective x).choose_spec⟩).trans
      (MulOpposite.opMulEquiv.symm.trans (basisEquiv L).symm.toMultiplicative)

def winding {x : Base L} (δ : FundamentalGroup (Base L) x) : ℤ × ℤ :=
  (windingIso L x δ).toAdd

theorem winding_eq {x : Base L} (γ : Path x x) (u : C(I,ℂ))
    (hu : projection L ∘ u = γ) :
    shift L (winding L (.of (.mk γ))) = u 1 - u 0 := by
  have h0 : projection L (u 0) = x := (congrFun hu 0).trans γ.source
  have h1 : projection L (u 1) = x := (congrFun hu 1).trans γ.target
  let g : group L := ⟨u 1 - u 0, (QuotientAddGroup.eq_zero_iff (N := group L) _).mp
    (show projection L (u 1 - u 0) = 0 by rw [map_sub,h0,h1,sub_self])⟩
  have h : (covering L).fundamentalGroupEquiv (x := x) ⟨u 0,h0⟩ (.of (.mk γ)) =
      .op (.ofAdd g) :=
    (covering L).fundamentalGroupToMulOpposite_apply_mk_eq hu rfl
      (show u 1 = u 1 - u 0 + u 0 from (sub_add_cancel _ _).symm)
  unfold winding windingIso
  rw [(covering L).fundamentalGroupEquiv_eq _ ⟨u 0,h0⟩,MulEquiv.trans_apply,h]
  exact congrArg Subtype.val ((basisEquiv L).apply_symm_apply g)

theorem lift_loop (s : ℂ) (γ : Path (projection L s) (projection L s)) :
    ∃ u : C(I,ℂ), projection L ∘ u = γ ∧ u 0 = s ∧
      u 1 = s + shift L (winding L (.of (.mk γ))) := by
  let c := (covering L).isCoveringMap (projection L) (group L)
  let u := c.liftPath γ.toContinuousMap s γ.source
  have hu : projection L ∘ u = γ := c.liftPath_lifts γ.toContinuousMap s γ.source
  have h0 : u 0 = s := c.liftPath_zero γ.toContinuousMap s γ.source
  exact ⟨u,hu,h0,by rw [winding_eq L γ u hu,h0,add_sub_cancel]⟩

def loop (s : ℂ) (n : ℤ × ℤ) : Path (projection L s) (projection L s) where
  toFun t := projection L (s + (t:ℝ) • shift L n)
  source' := by simp
  target' := by
    change projection L (s + (1:ℝ) • shift L n) = _
    rw [one_smul,map_add,shift_zero,add_zero]
  continuous_toFun := (covering L).continuous.comp (by fun_prop)

theorem winding_loop (s : ℂ) (n : ℤ × ℤ) :
    winding L (.of (.mk (loop L s n))) = n := by
  let u : C(I,ℂ) := ⟨fun t ↦ s + (t:ℝ) • shift L n,by fun_prop⟩
  apply (periods_bijective L).1
  apply Subtype.ext
  change shift L _ = shift L n
  rw [winding_eq L (loop L s n) u rfl]
  simp [u]

variable {Y : Type*} [AddCommGroup Y]

def rho (x : Base L) (a : Y) :
    FundamentalGroup (Base L) x →* Multiplicative Y :=
  (Translations.period a).toMultiplicative.comp (windingIso L x).toMonoidHom

def displacement {x : Base L} (a : Y) (γ : FundamentalGroup (Base L) x) :=
  (rho L x a γ).toAdd

theorem displacement_mul {x : Base L} (a : Y) (γ δ : FundamentalGroup (Base L) x) :
    displacement L a (γ * δ) = displacement L a γ + displacement L a δ := by
  unfold displacement
  rw [map_mul]
  rfl

theorem displacement_loop (s : ℂ) (a : Y) (n : ℤ × ℤ) :
    displacement L a (.of (.mk (loop L s n))) = Translations.period a n := by
  change Translations.period a (winding L (.of (.mk (loop L s n)))) = _
  rw [winding_loop]

theorem generators (s : ℂ) (a : Y) :
    displacement L a (.of (.mk (loop L s (1,0)))) = a ∧
    displacement L a (.of (.mk (loop L s (0,1)))) = 0 := by
  rw [displacement_loop,displacement_loop,Translations.period_first,Translations.period_second]
  exact ⟨rfl,rfl⟩

theorem image (s : ℂ) (a : Y) :
    range (displacement L (x := projection L s) a) = range (Translations.period a) := by
  ext y
  constructor
  · rintro ⟨γ,rfl⟩
    exact ⟨winding L γ,rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨.of (.mk (loop L s n)),displacement_loop L s a n⟩

theorem elliptic_lift (M : PeriodPair) (a : Base M) (s : ℂ) (y : Base M)
    (γ : Path (projection L s) (projection L s)) :
    ∃ η : Path (fiber L M a s y)
        (fiber L M a s (y + displacement L a (.of (.mk γ)))),
      project L M a ∘ η = γ ∧
      ∃ u : C(I,ℂ), projection L ∘ u = γ ∧ u 0 = s ∧ leaf L M a y ∘ u = η := by
  obtain ⟨u,hu,h₀,h₁⟩ := lift_loop L s γ
  let η : Path (fiber L M a s y) (fiber L M a s (y + displacement L a (.of (.mk γ)))) :=
    { toFun t := leaf L M a y (u t)
      source' := by rw [h₀]; rfl
      target' := by rw [h₁]; exact monodromy L M a s y _
      continuous_toFun := (show MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ × ℂ) (leaf L M a y) from
        fun z ↦ (leaf_derivative L M a y z).mdifferentiableAt).continuous.comp u.continuous }
  refine ⟨η,?_,u,hu,h₀,rfl⟩
  funext t
  exact (project_fiber L M a (u t) y).trans (congrFun hu t)

theorem affine_lift (b s y : ℂ) (γ : Path (projection L s) (projection L s)) :
    ∃ η : Path (Affine.fiber L b s y)
        (Affine.fiber L b s (y + displacement L b (.of (.mk γ)))),
      Affine.project L b ∘ η = γ ∧
      ∃ u : C(I,ℂ), projection L ∘ u = γ ∧ u 0 = s ∧ Affine.leaf L b y ∘ u = η := by
  obtain ⟨u,hu,h₀,h₁⟩ := lift_loop L s γ
  let η : Path (Affine.fiber L b s y) (Affine.fiber L b s (y + displacement L b (.of (.mk γ)))) :=
    { toFun t := Affine.leaf L b y (u t)
      source' := by rw [h₀]; rfl
      target' := by rw [h₁]; exact Affine.monodromy L b s y _
      continuous_toFun := (show MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ × ℂ) (Affine.leaf L b y) from
        fun z ↦ (Affine.leaf_derivative L b y z).mdifferentiableAt).continuous.comp u.continuous }
  refine ⟨η,?_,u,hu,h₀,rfl⟩
  funext t
  exact (Affine.project_fiber L b (u t) y).trans (congrFun hu t)

theorem horizontal_unique {Z : Type*} (leafMap : ℂ → Z)
    (s : ℂ) (γ : Path (projection L s) (projection L s)) (η₁ η₂ : I → Z)
    (h₁ : ∃ u : C(I,ℂ), projection L ∘ u = γ ∧ u 0 = s ∧ leafMap ∘ u = η₁)
    (h₂ : ∃ u : C(I,ℂ), projection L ∘ u = γ ∧ u 0 = s ∧ leafMap ∘ u = η₂) :
    η₁ = η₂ := by
  let c := (covering L).isCoveringMap (projection L) (group L)
  obtain ⟨u,hu,hs,rfl⟩ := h₁
  obtain ⟨v,hv,ht,rfl⟩ := h₂
  have he : u = v := ((c.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := s) γ.source).mpr
    ⟨hu,hs⟩).trans ((c.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := s) γ.source).mpr ⟨hv,ht⟩).symm
  rw [he]

open Weierstrass

theorem elliptic_closure (M : PeriodPair) (a : Base M) (ha : ¬ IsOfFinAddOrder a) (s : ℂ) :
    projectiveClosure (range (model M ∘ displacement L (x := projection L s) a)) =
      {p | Vanishes (equation M) p} ∧
    ∀ n (A : Curve M → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, Regular (fun p ↦ A p i j)) → ¬ Function.Injective A := by
  rw [range_comp,image,← range_comp]
  exact non_linear_closure ha

theorem affine_closure (b : ℂ) (hb : b ≠ 0) (s : ℂ) :
    let A := Translations.algebraicClosure (range (displacement L (x := projection L s) b))
    A = univ ∧ Translations.shear b ≠ 1 ∧
    (∀ z ∈ A, (Translations.shear z - 1)^2 = 0) ∧
    ∀ P Q : Set ℂ, Translations.algebraicClosure P = P → Translations.algebraicClosure Q = Q →
      P ∪ Q = A → P = univ ∨ Q = univ := by
  dsimp only
  rw [image]
  exact Translations.affine_line_translation hb

theorem periodic_endpoint {x : Base L} (γ : Path x x) (u : C(I,ℂ))
    (hu : projection L ∘ u = γ) :
    u 1 = u 0 + shift L (winding L (.of (.mk γ))) := by
  rw [winding_eq L γ u hu,add_sub_cancel]

theorem affine_endpoint {x : Base L} (γ : Path x x) (u : C(I,ℂ))
    (hu : projection L ∘ u = γ) (b y : ℂ) :
    Affine.leaf L b y (u 1) =
      Affine.fiber L b (u 0) (y + displacement L b (.of (.mk γ))) := by
  rw [periodic_endpoint L γ u hu]
  exact Affine.monodromy L b _ _ _

theorem elliptic_endpoint {x : Base L} (γ : Path x x) (u : C(I,ℂ))
    (hu : projection L ∘ u = γ) (M : PeriodPair) (a y : Base M) :
    leaf L M a y (u 1) = fiber L M a (u 0) (y + displacement L a (.of (.mk γ))) := by
  rw [periodic_endpoint L γ u hu]
  exact monodromy L M a _ _ _

end NonlinearBKNMorphism.Examples.EllipticSections.Monodromy
