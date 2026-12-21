import NonlinearBKNMorphism.Geometry.HarmonicMetrics.PolynomialTranslateOrbit

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open Module Matrix

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit

set_option maxHeartbeats 2400000

variable {G I : Type} [Group G] {a : G → I → ℂ} {f : G → ℂ}

def translate (f : G → ℂ) : G →* Module.End ℂ (orbit f) where
  toFun y :=
    { toFun := fun u => ⟨fun x => u.val (x*y),translate_mem y u.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext x
    change u.val (x * 1) = u.val x
    rw [mul_one]
  map_mul' y z := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext x
    change u.val (x * (y*z)) = u.val ((x*y)*z)
    rw [mul_assoc]

/-- Any regular function on the group is one matrix coefficient. The
representation is algebraic in exactly the same ambient coordinates. -/
theorem polynomial_coefficient (ha : ∀ i, Split a (fun x => a x i)) (hf : IsPoly a f) :
    ∃ (n : ℕ) (A : G →* Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
      (L : (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ i j, IsPoly a (fun x => A x i j)) ∧
      ∀ y, f y = L ((A y).mulVec v) := by
  have : FiniteDimensional ℂ (orbit f) := (split_of_poly ha hf).orbit_data.1
  let n := finrank ℂ (orbit f)
  let b := Module.finBasis ℂ (orbit f)
  let A : G →* Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (translate f)
  let v : orbit f := ⟨f,mem_orbit f⟩
  let e : orbit f →ₗ[ℂ] ℂ := (LinearMap.proj (1:G)).comp (orbit f).subtype
  refine ⟨n,A,b.equivFun v,e.comp b.equivFun.symm.toLinearMap,?_,?_⟩
  · intro i j
    let l : orbit f →ₗ[ℂ] ℂ := (LinearMap.proj i).comp b.equivFun.toLinearMap
    change IsPoly a (fun y => LinearMap.toMatrix b b (translate f y) i j)
    simp only [LinearMap.toMatrix_apply]
    exact test_translate ha hf (b j) l
  · intro y
    have hm : (A y).mulVec (b.equivFun v) = b.equivFun (translate f y v) :=
      LinearMap.toMatrix_mulVec_repr b b (translate f y) v
    rw [hm,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change f y = f (1*y)
    rw [one_mul]

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- Vectors for which a chosen linear test vanishes along the entire
monodromy orbit. Stability uses all points of the subgroup. -/
def vanishSpace (ρ : Γ →* G) (A : G →* Matrix (Fin n) (Fin n) ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ γ, L ((A (ρ γ)).mulVec v) = 0}
  zero_mem' := by intro γ; rw [Matrix.mulVec_zero,map_zero]
  add_mem' := by
    intro x y hx hy γ
    rw [Matrix.mulVec_add,map_add,hx γ,hy γ,add_zero]
  smul_mem' := by
    intro c v hv γ
    rw [Matrix.mulVec_smul,map_smul,hv γ,smul_zero]

theorem vanish_stable (ρ : Γ →* G) (A : G →* Matrix (Fin n) (Fin n) ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (δ : Γ) (v : Fin n → ℂ) (hv : v ∈ vanishSpace ρ A L) :
    (A (ρ δ)).mulVec v ∈ vanishSpace ρ A L := by
  intro γ
  rw [Matrix.mulVec_mulVec,← map_mul,← map_mul]
  exact hv (γ*δ)

theorem derivative_test (ρ : Γ →* G) (g : ℝ → G)
    (A : G →* Matrix (Fin n) (Fin n) ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (v w : Fin n → ℂ) (hw : w ∈ vanishSpace ρ A L)
    (hd : HasDerivAt (fun t => (A (g t)).mulVec v) w 0) (γ : Γ) :
    HasDerivAt (fun t => L ((A (ρ γ * g t)).mulVec v)) 0 0 := by
  let l := (L.comp (Matrix.toLin' (A (ρ γ)))).toContinuousLinearMap.restrictScalars ℝ
  have h := (l.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hz : l w = 0 := hw γ
  rw [hz] at h
  simp only [map_mul,← Matrix.mulVec_mulVec]
  exact h

/-- Derivative preservation in algebraic representations puts the
entire one-parameter subgroup in the joint monodromy closure. -/
theorem joint_closure_of_invariance {r s : ℕ}
    (ρ : Γ →* LinearUnits r × LinearUnits s)
    (g : ℝ → LinearUnits r × LinearUnits s)
    (h₀ : g 0 = 1) (hm : ∀ t u, g (t+u) = g t * g u)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => productEntries (g t) i) 0)
    (hinv : ∀ n (A : (LinearUnits r × LinearUnits s) →* Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, IsPoly productEntries (fun y => A y i j)) →
      ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ γ, ∀ v ∈ W, (A (ρ γ)).mulVec v ∈ W) →
      ∀ v ∈ W, ∃ w ∈ W, HasDerivAt (fun t => (A (g t)).mulVec v) w 0)
    (t : ℝ) : g t ∈ productZarClosure (Set.range ρ) := by
  apply zarClosure_of_subgroup_velocity ρ g h₀ hm hd _ t
  intro P hP γ
  let f := fun x : LinearUnits r × LinearUnits s => MvPolynomial.eval (productEntries x) P
  obtain ⟨n,A,v,L,hA,he⟩ := polynomial_coefficient split_product (show IsPoly productEntries f from
    ⟨P,fun _ => rfl⟩)
  have hv : v ∈ vanishSpace ρ A L := fun δ => (he (ρ δ)).symm.trans (hP δ)
  obtain ⟨w,hw,hder⟩ := hinv n A hA _ (vanish_stable ρ A L) v hv
  change HasDerivAt (fun u => f (ρ γ * g u)) 0 0
  simp_rw [he]
  exact derivative_test ρ g A L v w hw hder γ

end ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit
end
