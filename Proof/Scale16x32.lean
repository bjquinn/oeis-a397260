import Scale16x31
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe16_1599799 : Region roster16 16 1599799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159979 : Region roster16 16 159979 4 := by
  apply twig (by decide) (by decide) (by decide) [1599793,1599795,1599797,1599798,1599799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_1599793
  · exact stripe16_1599795
  · exact stripe16_1599797
  · exact stripe16_1599798
  · exact stripe16_1599799

theorem stripe16_15997 : Region roster16 16 15997 3 := by
  apply twig (by decide) (by decide) (by decide) [159973,159975,159977,159978,159979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl
  · exact stripe16_159973
  · exact stripe16_159975
  · exact stripe16_159977
  · exact stripe16_159978
  · exact stripe16_159979

theorem stripe16_1599879 : Region roster16 16 1599879 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159987 : Region roster16 16 159987 4 := by
  apply twig (by decide) (by decide) (by decide) [1599879] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe16_1599879

theorem stripe16_1599895 : Region roster16 16 1599895 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599897 : Region roster16 16 1599897 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599898 : Region roster16 16 1599898 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599899 : Region roster16 16 1599899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159989 : Region roster16 16 159989 4 := by
  apply twig (by decide) (by decide) (by decide) [1599895,1599897,1599898,1599899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe16_1599895
  · exact stripe16_1599897
  · exact stripe16_1599898
  · exact stripe16_1599899

theorem stripe16_15998 : Region roster16 16 15998 3 := by
  apply twig (by decide) (by decide) (by decide) [159987,159989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe16_159987
  · exact stripe16_159989

theorem stripe16_1599915 : Region roster16 16 1599915 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599917 : Region roster16 16 1599917 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_1599919 : Region roster16 16 1599919 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe16_159991 : Region roster16 16 159991 4 := by
  apply twig (by decide) (by decide) (by decide) [1599915,1599917,1599919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe16_1599915
  · exact stripe16_1599917
  · exact stripe16_1599919

#print axioms stripe16_159991
end RecordPacking.Thin
