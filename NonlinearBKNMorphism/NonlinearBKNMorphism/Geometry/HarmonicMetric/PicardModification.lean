import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardBranch
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModifiedShear
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlas

/-!
# The modified rank-two bundle in Poincaré coordinates

Tensoring both summands by the varying line replaces the pair of
opposite characters by the square and the trivial character. The
projective bundle is unchanged. At the branch the two columns are
taken in the elementary modification itself.
-/

noncomputable section
open Complex Set Filter Topology
open scoped Manifold ContDiff Classical
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled
open Examples Poincare
local notation "J" => 𝓘(ℂ,ℂ)
local notation "V" => ℂ × ℂ

namespace Branch
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (B : Branch S)

def swapFrame (t : ℂ) : V →ₗ[ℂ] V where
  toFun v := (v.1+t*v.2,v.1)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

def restoreFrame (t : ℂ) : V →ₗ[ℂ] V where
  toFun v := (v.2,(v.1-v.2)/t)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

def diagonal (r : ℂ) : V →ₗ[ℂ] V where
  toFun v := (r*v.1,v.2)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

def toPair (i s : S) : V →ₗ[ℂ] V :=
  if i = B.o ∧ s ≠ B.o then swapFrame (B.t s) else LinearMap.id

def ofPair (i s : S) : V →ₗ[ℂ] V :=
  if i = B.o ∧ s ≠ B.o then restoreFrame (B.t s) else LinearMap.id

theorem to_of (i s : S) (hi : s ∈ B.U i) (v : V) :
    B.toPair i s (B.ofPair i s v) = v := by
  unfold toPair ofPair
  split
  · next h =>
      have ht := B.t_ne s (h.1 ▸ hi) h.2
      change (v.2 + B.t s * ((v.1-v.2)/B.t s),v.2) = v
      rw [mul_div_cancel₀ _ ht,add_sub_cancel]
  · rfl

theorem of_to (i s : S) (hi : s ∈ B.U i) (v : V) :
    B.ofPair i s (B.toPair i s v) = v := by
  unfold ofPair toPair
  split
  · next h =>
      have ht := B.t_ne s (h.1 ▸ hi) h.2
      change (v.1,(v.1 + B.t s * v.2 - v.1)/B.t s) = v
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ ht]
  · rfl

def transport (i j : S) (c : ℂ) (s : S) (z : ℂ) : V →ₗ[ℂ] V :=
  (B.ofPair j s).comp ((diagonal (g c (B.w j s - B.w i s) z (B.w i s) ^ 2)).comp
    (B.toPair i s))

theorem transport_eq (i j : S) (c : ℂ) (s : S) (z : ℂ) (v : V) :
    B.transport i j c s z v =
    B.ofPair j s (diagonal (g c (B.w j s - B.w i s) z (B.w i s) ^ 2) (B.toPair i s v)) := rfl

theorem transport_id (i s : S) (hi : s ∈ B.U i) (z : ℂ) (v : V) :
    B.transport i i 0 s z v = v := by
  rw [transport_eq,sub_self,g_period (m := 0) (by simp),zpow_zero,one_pow]
  simpa [diagonal] using B.of_to i s hi v

theorem transport_comp (i j k s : S) (hi : s ∈ B.U i) (hj : s ∈ B.U j)
    (hk : s ∈ B.U k) (c : ℂ) (hc : c ∈ Square.lattice)
    (d : ℂ) (hd : d ∈ Square.lattice) (z : ℂ) (v : V) :
    B.transport j k d s (z+c) (B.transport i j c s z v) =
      B.transport i k (c+d) s z v := by
  have e := g_add hc (B.agrees i j s hi hj) hd (B.agrees j k s hj hk) z (B.w i s)
  rw [add_sub_cancel,show B.w j s - B.w i s + (B.w k s - B.w j s) =
    B.w k s - B.w i s by abel] at e
  rw [transport_eq,transport_eq,transport_eq,B.to_of j s hj,← e,mul_pow]
  apply congrArg (B.ofPair k s)
  exact Prod.ext (mul_assoc _ _ _).symm rfl

theorem central_transport {c : ℂ} {m : ℤ} (hm : (m : ℝ) = c.re)
    {s : S} (hs : s ∈ B.U B.o) (z : ℂ) (v : V) :
    B.transport B.o B.o c s z v =
      (v.1, Lattice.shear m (B.t s) * v.1 + Lattice.a (B.t s) ^ (2*m) * v.2) := by
  rw [transport_eq,sub_self,B.center s hs,g_branch hm (B.good s hs),← zpow_ofNat,← zpow_mul,mul_comm m]
  by_cases he : s = B.o
  · subst s
    simp [ofPair,toPair,B.t_zero,Lattice.shear,Lattice.a,Lattice.plus,Lattice.minus,diagonal]
  · have ht := B.t_ne s hs he
    simp [ofPair,toPair,he,diagonal,restoreFrame,swapFrame,Lattice.shear]
    field_simp
    ring

end Branch
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
