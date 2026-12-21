import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarData
noncomputable section
open Filter
open scoped Topology
namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
set_option maxHeartbeats 2400000

namespace Scale
def Geometric (u : ℕ → ℝ) : Prop := (∀ i, 0 ≤ u i) ∧
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ i, u i ≤ A * B ^ i

namespace Geometric
variable {u v : ℕ → ℝ}

theorem fixed (x : ℝ) (hx : 0 ≤ x) : Geometric (fun _ => x) :=
  ⟨fun _ => hx,max 1 x,1,le_max_left _ _,le_rfl,fun i => by simpa using le_max_right (1:ℝ) x⟩

theorem add (hu : Geometric u) (hv : Geometric v) :
    Geometric (fun i => u i + v i) := by
  obtain ⟨hu,A,B,ha,hb,hu'⟩ := hu
  obtain ⟨hv,C,D,hc,hd,hv'⟩ := hv
  refine ⟨fun i => add_nonneg (hu i) (hv i), A+C,max B D,by linarith,
    hb.trans (le_max_left _ _),fun i => ?_⟩
  rw [add_mul]
  apply (add_le_add (hu' i) (hv' i)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) (by linarith))
    (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) (by linarith))

theorem mul (hu : Geometric u) (hv : Geometric v) :
    Geometric (fun i => u i * v i) := by
  obtain ⟨hu,A,B,ha,hb,hu'⟩ := hu
  obtain ⟨hv,C,D,hc,hd,hv'⟩ := hv
  refine ⟨fun i => mul_nonneg (hu i) (hv i), A*C,B*D,one_le_mul_of_one_le_of_one_le ha hc,
    one_le_mul_of_one_le_of_one_le hb hd,fun i => ?_⟩
  rw [mul_pow,mul_mul_mul_comm A C]
  exact mul_le_mul (hu' i) (hv' i) (hv i) ((hu i).trans (hu' i))

theorem pow (hu : Geometric u) (n : ℕ) : Geometric (fun i => u i ^ n) := by
  induction n with
  | zero => simpa using fixed 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hu

theorem down (hv : Geometric v) (h : ∀ i, 0 ≤ u i) (he : ∀ i, u i ≤ v i) :
    Geometric u := by
  obtain ⟨_,A,B,ha,hb,hv'⟩ := hv
  exact ⟨h,A,B,ha,hb,fun i => (he i).trans (hv' i)⟩
end Geometric

def cost (D : ℝ) : ℝ := 1 + 2^16 + 2^16*D
def width (i : ℕ) : ℝ := 12 * 2 ^ i
theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem geometric_width : Geometric width :=
  ⟨fun i => (width_pos i).le,12,2,by norm_num,by norm_num,fun _ => le_rfl⟩

theorem width_eq (i : ℕ) :
    outerRadius i - innerRadius i = 1 / width i ∧
    radius i - outerRadius i = 1 / width i ∧
    innerRadius i - radius (i+1) = 1 / width i := by
  simp only [innerRadius,outerRadius,radius,one_div,inv_pow,width,pow_succ]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

variable {C P : ℕ → ℝ} {D : ℝ}
theorem cost_nn (hD : 0 ≤ D) : 0 ≤ cost D := by unfold cost; positivity

theorem rate_geo (hC : ∀ j, 1 ≤ C j) (m j : ℕ) :
    Geometric (fun i => rate C (innerRadius i) (outerRadius i) m j) := by
  have hr (i : ℕ) : 0 ≤ innerRadius i ∧ innerRadius i < outerRadius i ∧
      outerRadius i + innerRadius i ≤ 2 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := radius_bounds i
    exact ⟨by linarith,h₃,by linarith⟩
  have hsum : Geometric (fun i => outerRadius i + innerRadius i) :=
    (Geometric.fixed 2 zero_le_two).down (fun i => add_nonneg
      ((hr i).1.trans (hr i).2.1.le) (hr i).1) (fun i => (hr i).2.2)
  have hinv : Geometric (fun i => (outerRadius i - innerRadius i)⁻¹) := by
    simp only [(width_eq _).1,one_div,inv_inv]
    exact geometric_width
  have h₁ := Geometric.fixed (2:ℝ) zero_le_two
  have h₂ := Geometric.fixed (1:ℝ) zero_le_one
  have hc := Geometric.fixed (C (j+1)) (zero_le_one.trans (hC (j+1)))
  exact (h₂.add ((h₁.mul hsum).mul (h₁.mul ((h₁.pow j).mul
    ((hc.mul (hinv.pow (j+1))).mul (h₂.pow j)))))).pow m

def gate (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (P : ℕ → ℝ) (j i : ℕ) :=
  P j * (1 + ((j:ℝ)^2 * (2 * width i))^j + 1 +
    rate C (innerRadius i) (outerRadius i) m (j+2) * cost D)

theorem gate_geo (hC : ∀ j, 1 ≤ C j) (m : ℕ) (hD : 0 ≤ D) (hP : ∀ j, 1 ≤ P j) (j : ℕ) :
    Geometric (gate C m D P j) := by
  have h := Geometric.fixed (1:ℝ) zero_le_one
  have h' := Geometric.fixed (2:ℝ) zero_le_two
  have hb := Geometric.fixed ((j:ℝ)^2) (by positivity)
  exact (Geometric.fixed (P j) (zero_le_one.trans (hP j))).mul
    (((h.add ((hb.mul (h'.mul geometric_width)).pow j)).add h).add
      ((rate_geo hC m (j+2)).mul (Geometric.fixed (cost D) (cost_nn hD))))

def total (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (P : ℕ → ℝ) (i : ℕ) :=
  48 * (3 * (m:ℝ) + 4) + 32 * width i +
  rate C (innerRadius i) (outerRadius i) m 1 * cost D +
  rate C (innerRadius i) (outerRadius i) m 2 * cost D +
  gate C m D P 16 i

theorem total_geo (hC : ∀ j, 1 ≤ C j) (m : ℕ) (hD : 0 ≤ D) (hP : ∀ j, 1 ≤ P j) :
    Geometric (total C m D P) := by
  have h := Geometric.fixed (cost D) (cost_nn hD)
  have h' := Geometric.fixed (48 * (3 * (m:ℝ) + 4)) (by positivity)
  have hw := (Geometric.fixed 32 (by norm_num)).mul geometric_width
  exact ((((h'.add hw).add ((rate_geo hC m 1).mul h)).add
    ((rate_geo hC m 2).mul h)).add (gate_geo hC m hD hP 16))

end Scale

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
